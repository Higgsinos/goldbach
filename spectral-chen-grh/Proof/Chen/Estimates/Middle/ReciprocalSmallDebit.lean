import Chen.Estimates.Middle.ReciprocalSmallLog

noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Intervals.Rows.Ordered.Grid
open Window.Fast
set_option maxHeartbeats 1500000
variable {n d k i b r : ℕ}

def factorOK (n d : ℕ) : Prop := d = 0 ∨ 1 < d ∧ d < n ∧ n%d = 0
instance (n d : ℕ) : Decidable (factorOK n d) := by unfold factorOK; infer_instance

def upd (n d k b : ℕ) := b + charge n d - debitMid n k

lemma next_state (hn : 3 < n) (ho : n%2=1) (hd : factorOK n d) (h : State n b)
    (hk : 2^k ≤ n-1) : State (n-2) (upd n d k b) := by
  have ha := log_pos (show 1 < (↑(n-2:ℕ):ℝ) by exact_mod_cast (show 1 < n-2 by omega))
  apply backward hn ho hd h ha le_rfl
  have he : b + charge n d ≤ upd n d k b + debitMid n k := by unfold upd; omega
  have he' : (b:ℝ)+charge n d ≤ (upd n d k b:ℝ)+debitMid n k := by exact_mod_cast he
  have hi := div_le_div_of_nonneg_right he' scale_pos.le
  rw [add_div,add_div] at hi
  linarith only [hi,debitMid_le hn hk]

def markOK (n d b i r : ℕ) : Bool :=
  let a := Nat.log2 (n-2)
  let c := Nat.log2 n + 1
  let l := loLog n c
  decide (0 < i ∧ 2^a ≤ n-2 ∧ n ≤ 2^c ∧ 0 < l ∧ 32*hiLog (n-2) a ≤ i*scale ∧
    b + charge n d + up (i*scale*scale) (32*l) ≤ r+scale)

lemma at_mark (hn : 3 < n) (ho : n%2=1) (hd : factorOK n d) (h : State n b)
    (hi : markOK n d b i r = true) :
    ∀ v : ℝ, (i:ℝ)/32 ≤ v → Cap (i/32) v (r/scale) := by
  unfold markOK at hi
  obtain ⟨hi',ha,hc,hl,hu,hb⟩ := of_decide_eq_true hi
  let l := loLog n (Nat.log2 n + 1)
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have hs := scale_pos
  have h₁ : 0 < (i:ℝ)/32 := by positivity
  have h₂ : log (↑(n-2:ℕ):ℝ) ≤ (i:ℝ)/32 := by
    apply (log_hi ha).trans
    rw [div_le_div_iff₀ hs (by norm_num),mul_comm]
    exact_mod_cast hu
  apply backward hn ho hd h h₁ h₂
  have h₃ := log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n by omega))
  have he : log ((i:ℝ)/32)-log (log n) ≤ ((i:ℝ)/32)/(l/scale) - 1 := by
    rw [←log_div h₁.ne' h₃.ne']
    exact (log_le_sub_one_of_pos (div_pos h₁ h₃)).trans
      (sub_le_sub (div_le_div_of_nonneg_left h₁.le (div_pos hp hs)
        (log_lo (by omega) hc)) le_rfl)
  have h₄ : ((i:ℝ)/32)/(l/scale) ≤ (up (i*scale*scale) (32*l):ℝ)/scale := by
    rw [le_div_iff₀ hs]
    apply le_trans _ (up_bound (show 0 < (↑(32*l:ℕ):ℝ) by push_cast; positivity))
    push_cast
    exact le_of_eq (by field_simp)
  have ht : (b:ℝ)+charge n d+up (i*scale*scale) (32*l) ≤ (r:ℝ)+scale := by exact_mod_cast hb
  have h₅ := div_le_div_of_nonneg_right ht hs.le
  rw [add_div,add_div,add_div,div_self hs.ne'] at h₅
  linarith only [h₅,h₄,he]

end SignedReflection.Reciprocal.Small
