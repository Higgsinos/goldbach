import SpectralChen.Reflection.GlobalOrderedBinFine

/-! Uniform grid bound. The far interval is priced once and all interior
endpoint corrections telescope, even when the interval crosses log 13. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets
variable {K i j jmax : ℕ}

theorem tick_step (hK0 : 0 < K) (hj : 13*K ≤ j) :
    log ((j:ℝ)+1) - log j + (err K j:ℝ)/2^52 ≤
      (tick K (j+1):ℝ)/2^52 + (err K (j+1):ℝ)/2^52 := by
  have hj₀ : 0 < j := by omega
  have h : cubic j + err K j ≤ tick K (j+1)+err K (j+1) := by
    rw [tick,ite_eq_right (by omega),Nat.add_sub_cancel]
    omega
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h'
  have hb := cubic_bound hj₀
  rw [log_div (by positivity) (by positivity)] at hb
  linarith only [h',hb]

theorem telescope (hK0 : 0 < K) (hi : 13*K ≤ i) (hij : i ≤ j) :
    log j - log i + (err K i:ℝ)/2^52 ≤
      (↑(∑ k ∈ Ioc i j, tick K k):ℝ)/2^52 + (err K j:ℝ)/2^52 := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ioc_succ_top hj,Nat.cast_add (∑ k ∈ Ioc i j, tick K k),Nat.cast_succ]
    linarith only [ih,tick_step hK0 (hi.trans hj)]

theorem far_interval (g : GRH) (hK0 : 0 < K) (hi : 13*K ≤ i)
    (hij : i ≤ j) (hj : 13*K < j) :
    Charge ((i:ℝ)/K) ((j:ℝ)/K)
      ((↑((∑ k ∈ Ioc i j, tick K k)+extra K j:ℕ):ℝ)/2^52) := by
  intro s hs
  have h₁ : 13 ≤ (i:ℝ)/K := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hi)
  have h₂ : (i:ℝ)/K ≤ (j:ℝ)/K :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have h := far g h₁ h₂ s (fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2.2.1.le,(hs p hp).2.2.2⟩)
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  rw [div_div_div_cancel_right₀ (by positivity),log_div (by positivity) (by positivity)] at h
  rw [extra,ite_eq_left hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,err_bound hK0 hi,err_bound hK0 hj.le,telescope hK0 hi hij]

theorem grid_bound (g : GRH) (hK : K ∣ 32) (hK0 : 0 < K)
    (_hi : K*153/32 ≤ i) (hij : i ≤ jmax) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((jmax:ℝ)/K)) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤
      (↑((∑ j ∈ Ioc i jmax, tick K j)+extra K jmax:ℕ):ℝ)/2^52 := by
  rcases le_or_gt jmax (13*K) with hj|hj
  · rw [extra,ite_eq_right (not_lt.mpr hj),add_zero]
    exact fine hK hK0 hij hj s hs
  rcases le_total (13*K) i with hi|hi
  · exact far_interval g hK0 hi hij hj s hs
  rw [← sum_Ioc_consecutive (tick K) hi hj.le,add_assoc,Nat.cast_add,add_div]
  exact ((fine hK hK0 hi le_rfl).add (far_interval g hK0 le_rfl hj.le hj)) s hs

end SpectralChen.Intervals.Rows.Ordered.Grid
