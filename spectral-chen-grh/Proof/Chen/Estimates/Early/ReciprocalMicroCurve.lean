import Chen.Estimates.Early.ReciprocalMicroStrip
import Chen.Estimates.Early.ReciprocalMicroCompare
import Chen.Estimates.Early.ReciprocalMicroExp

namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
variable {y w H : ℕ}

lemma vec_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    vec B f (n+1) = f 0 + vec B (fun i => f (i+1)) n * B := by
  rw [vec_sum,sum_range_succ',vec_sum,add_comm _ (f 0 * _),sum_mul]
  simp [pow_succ,mul_assoc]

lemma vec_shift (hB : 0 < B) (f : ℕ → ℕ) (a b : ℕ) (h : ∀ i < a, f i < B) :
    vec B f (a+b) / B^a = vec B (fun i => f (a+i)) b := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,vec_head,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt (h 0 (by omega)),zero_add,ih (fun i => f (i+1)) (fun i hi => h _ (by omega))]
    simp_rw [Nat.succ_add]

lemma vec_tail (f : ℕ → ℕ) (a b : ℕ) :
    vec 1 (fun i => f (a+i)) b ≤ vec 1 f (a+b) := by
  rw [vec_one,vec_one,sum_range_add]
  exact Nat.le_add_left _ _

lemma sum_cap (f : ℕ → ℕ) (hi : i < n) : f i ≤ vec 1 f n := by
  rw [vec_one]
  exact single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

def shifted (y t : ℕ) := strip t / R^(y-256)
lemma shifted_spec (ht : t < 105) (hl : 256 ≤ y) (hu : y ≤ 834) :
    shifted y t = vec R (fun j => masked t (y+j)) (834-y) ∧
    vec 1 (fun j => masked t (y+j)) (834-y) ≤ 20000000000 := by
  obtain ⟨h₁,h₂⟩ := strips ht
  let f := fun i => masked t (256+i)
  have he : 578 = y-256+(834-y) := by omega
  have hc : ∀ i < y-256, f i < R := by
    intro i hi
    exact (sum_cap (n:=578) f (by omega : i < 578)).trans_lt (h₂.trans_lt (by decide))
  have ee : (fun i => f (y-256+i)) = (fun i => masked t (y+i)) := by
    funext i
    unfold f
    rw [←add_assoc,Nat.add_sub_cancel' hl]
  rw [shifted,h₁,he,vec_shift (by decide : 0 < R) f _ _ hc,ee]
  exact ⟨rfl,by rw [←ee]; exact (vec_tail _ _ _).trans (by rwa [←he])⟩

def curveCheck (y w n H t : ℕ) :=
  Cmp.below n (shifted y t * w * 15) (H * (score t * E))

structure Curve (y w n H : ℕ) : Prop where
  low : 256 ≤ y
  high : y ≤ 834
  shape : vec 1 (atN R H) n ≤ 10000000000000
  zero : atN R H 0 = 0
  bound : ∀ t : Fin 105, curveCheck y (vec R (lane32 w) 512) n H t.val = true

lemma lane32_lt (w i : ℕ) : lane32 w i < 2^32 := Nat.mod_lt _ (by decide)
lemma win_total (w : ℕ) : vec 1 (lane32 w) 512 ≤ 512*2^32 := by
  rw [vec_one]
  exact (sum_le_sum (s:=range 512) (fun i _ => (lane32_lt w i).le)).trans (by simp)

lemma Curve.spec (h : Curve y w n H) (ht : t < 105) (hk : k < n) :
    (∑ j ∈ range (834-y), ∑ l ∈ range 512, if j+l=k then masked t (y+j) * lane32 w l else 0) * 15
      ≤ atN R H k * (score t * E) := by
  obtain ⟨he,hm⟩ := shifted_spec ht h.low h.high
  let f := fun j => masked t (y+j)
  let g := lane32 w
  let D := vec R f (834-y) * vec R g 512
  have hx : vec 1 f (834-y) * vec 1 g 512 ≤ 20000000000 * (512*2^32) :=
    Nat.mul_le_mul hm (win_total _)
  have hx' := hx.trans_lt (by decide : 20000000000 * (512*2^32) < R)
  have hd : ∀ i < n, Cmp.lane D i * 15 < Cmp.guard := by
    intro i _
    change atN R D i * 15 < _
    unfold D
    rw [vec_prod (by decide : 0 < R) f g _ _ _ hx']
    apply lt_of_le_of_lt _ (show 20000000000 * (512*2^32) * 15 < Cmp.guard by decide)
    apply Nat.mul_le_mul_right
    apply le_trans _ hx
    rw [vec_one,vec_one,sum_mul_sum]
    exact sum_le_sum fun j _ => sum_le_sum fun l _ => by split <;> simp
  have hp : ∀ i < n, Cmp.lane H i * (score t * E) < Cmp.guard := by
    intro i hi
    have hi' := (sum_cap (atN R H) hi).trans h.shape
    exact (Nat.mul_le_mul hi' (Nat.mul_le_mul_right E (score_range t).2)).trans_lt (by decide)
  have hs : Cmp.Small n (D * 15) := by
    intro i hi
    rw [Cmp.lane_mul hi (fun j hj => (hd j hj).trans Cmp.guard_lt)]
    exact hd i hi
  have hs' : Cmp.Small n (H * (score t * E)) := by
    intro i hi
    rw [Cmp.lane_mul hi (fun j hj => (hp j hj).trans Cmp.guard_lt)]
    exact hp i hi
  have hb := h.bound ⟨t,ht⟩
  change curveCheck y _ n H t = true at hb
  rw [curveCheck,he] at hb
  have hq := Cmp.below_spec hs hs' hb hk
  rw [Cmp.lane_mul hk (fun j hj => (hd j hj).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun j hj => (hp j hj).trans Cmp.guard_lt)] at hq
  change atN R D k * 15 ≤ _ at hq
  unfold D at hq
  rw [vec_prod (by decide : 0 < R) f g _ _ _ hx'] at hq
  exact hq

end SignedReflection.Reciprocal.Micro
