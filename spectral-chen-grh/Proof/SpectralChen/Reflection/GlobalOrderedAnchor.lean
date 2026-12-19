import SpectralChen.Reflection.GlobalOrderedAnchorData
import Chen.Estimates.Common.ReciprocalProduct

/-! Soundness of the lower list. Every coordinate is prime and appears once. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset SignedReflection.Reciprocal.Clock
variable {n m a r p w k : ℕ}

def Upper (n r : ℕ) := 32 ≤ n ∧ ∀ s : Finset ℕ,
  (∀ q ∈ s, 3 ≤ q) → (∀ q, q.Prime → 3 ≤ q → q ≤ n → q ∈ s) →
    W s * scale ≤ (r:ℝ)

theorem prime {h : ℕ} (hp : 2 ≤ p) (hb : p ≤ threshold p*threshold p)
    (he : (Nat.factorial (threshold p)*h)%p = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp,?_⟩
  intro d hd h₁ h₂
  have h₃ : d ≤ threshold p := by nlinarith [Nat.sqrt_le p]
  have h₄ := dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega : 0<d) h₃) h
  have h₅ := Nat.mod_add_div (Nat.factorial (threshold p)*h) p
  rw [he] at h₅
  rw [← h₅] at h₄
  have h₆ := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h₂ _)).mpr h₄
  have := Nat.eq_one_of_dvd_one h₆
  omega

theorem start : Upper 32 203109741210938 := by
  refine ⟨le_rfl,?_⟩
  intro s hs hp
  let base : Finset ℕ := {3,5,7,11,13,17,19,23,29,31}
  have he : base ⊆ s := by
    intro q h
    simp only [base,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply hp <;> norm_num
  have hu : W s ≤ W base := by
    refine prod_le_prod_of_subset_of_le_one₀ he ?_ ?_
    · intro q h
      have : (3:ℝ) ≤ q := by exact_mod_cast hs q h
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    intro q h _
    have : (3:ℝ) ≤ q := by exact_mod_cast hs q h
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
  refine (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans ?_
  norm_num [W,base,scale,prod_insert]

theorem Upper.next (h : Upper n r) (hn : n < p) (hp : p.Prime) : Upper p (step p r) := by
  refine ⟨h.1.trans hn.le,?_⟩
  intro s hs hall
  have hn' := h.1
  have h₁ := h.2 (s.erase p) (fun q hq => hs q (mem_erase.mp hq).2)
    (fun q hq h₁ h₂ => mem_erase.mpr ⟨by omega,hall q hq h₁ (by omega)⟩)
  have h₂ : W s = (1-1/((p:ℝ)-1))*W (s.erase p) :=
    (mul_prod_erase s _ (hall p hp (by omega) le_rfl)).symm
  have h₃ : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have hf : 0 ≤ 1-1/((p:ℝ)-1) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  rw [h₂,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ hf).trans ?_
  have he : r*(p-2) ≤ (p-1)*step p r := by
    have := Nat.div_add_mod (r*(p-2)+(p-2)) (p-1)
    have := Nat.mod_lt (r*(p-2)+(p-2)) (by omega : 0 < p-1)
    unfold step
    omega
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at he'
  push_cast at he'
  have : 0 < (p:ℝ)-1 := by linarith
  field_simp
  linarith only [he']

theorem run_sound (hc : run m a n r w k = true) (h : Upper n r) : Upper m a := by
  induction k generalizing n r w with
  | zero =>
    simp only [run,decide_eq_true_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact h
  | succ k ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := hc
    have := h.1
    exact ih h₄ (h.next h₁ (prime (by omega) h₂ h₃))

theorem Cert.sound (hc : Cert n r m a) (h : Upper n r) : Upper m a := by
  induction hc with
  | part _ _ he => exact run_sound he h
  | join _ _ h₁ h₂ => exact h₂ (h₁ h)

def U := log 1048576

theorem bounds : 13.8629 ≤ U ∧ U ≤ 13.863 :=
  by
    rw [U,show (1048576:ℝ)=2^20 by norm_num,log_pow]
    push_cast
    constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

theorem upper (s : Finset ℕ) (hs : ∀ q ∈ s, 3 ≤ q)
    (hp : ∀ q, q.Prime → 3 ≤ q → q ≤ 1048576 → q ∈ s) :
    U*W s ≤ 0.7413 := by
  have h := (data.sound start).2 s hs (fun q hq h₁ h₂ => hp q hq h₁ (by omega))
  unfold scale at h
  push_cast at h
  refine (mul_le_mul_of_nonneg_right bounds.2 (W_pos hs).le).trans ?_
  linarith only [h]

end SpectralChen.Intervals.Rows.Ordered.Anchor
