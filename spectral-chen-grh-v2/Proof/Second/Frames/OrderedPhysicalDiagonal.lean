import Second.Frames.WeightedJoint
import Second.Frames.Ordered

/-! The diagonal physical-signal bound in the middle range, applied to the
actual ordered reflected-prime mass before any row price is introduced. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows

variable (c : Cell)

theorem ordered_physical_diagonal {N K U : ℕ} (hN : 0<N) (hK : 0<K) (hKU : K≤ U)
    (hz : 2≤ c.z) (hU : (U:ℝ)≤ exp (c.Y-c.h)) {α M D : ℝ} (hα : 0<α) (hM : 0<M)
    (A : Finset ℕ→Finset ℕ→ℝ) (P : Finset ℕ→ℝ)
    (hA : ∀ d e,d∈labels K N U→e∈labels K N U→0≤ A d e)
    (hAs : ∀ d e,A d e=A e d) (hP : ∀ d∈labels K N U,P d≤ M)
    (herr : ∀ d e,d∈labels K N U→e∈labels K N U→
      |gram (c.sample N) (maskedWeight c N K α) (fun d i=>column N d (prod i)) d e-
        (if d=e then P d else 0)|≤ A d e)
    (hmean : meanPrice (labels K N U) colH (rowPrice (labels K N U) A colH)≤ D)
    (hden : 0<1-2*(1/(c.z-1))*(1+D/M)) :
    c.L N (reflectedPrime N U)/(((N:ℝ)/6)*V N c.z)≤
      (α/(V N c.z*columnMass (labels K N U) colH))*((M+D)/(1-2*(1/(c.z-1))*(1+D/M))) := by
  let J:=labels K N U
  let R:=c.sample N
  let S:=trueRows c N U
  let W:=maskedWeight c N K α
  let E:=rowPrice J A colH
  let ε:=1/(c.z-1)
  let m:=meanPrice J colH E
  let G:=columnMass J colH
  have hU' : 1≤ U := by omega
  have hG : 0<G := columnMass_pos K N hU'
  have hε : 0≤ε := by unfold ε; exact div_nonneg zero_le_one (by linarith)
  have hs : S⊆R := filter_subset _ _
  have hw : ∀ i∈R,0≤ W i := fun i _=>maskedWeight_nonneg c N K α hα i
  have hθ : ∀ i∈S,(N-prod i).Prime ∧ U<N-prod i := fun _ hi=>(mem_filter.mp hi).2
  have hE : ∀ d∈J,0≤ E d := fun d hd=>rowPrice_nonneg J A colH hA (fun d hd=>colH_pos hd) hd
  have hm0 : 0≤ m := by unfold m meanPrice; exact div_nonneg (sum_nonneg fun d hd=>mul_nonneg (sq_nonneg _) (hE d hd)) hG.le
  have hratio := div_le_div_of_nonneg_right hmean hM.le
  have hden' : 1-2*ε*(1+D/M)≤1-2*ε*(1+m/M) := by
    have hh:=mul_le_mul_of_nonneg_left (add_le_add_right hratio 1) (show 0≤2*ε by positivity)
    linarith
  have hrow : ∀ i∈S,(∑ d∈J.filter (fun d=>lost d (prod i)),(colH d)^2)≤ G*ε :=
    fun i hi=>loss_ordered c N K U hz hU i (hs hi)
  have hgram := diagonal_gram R J W (fun d i=>column N d (prod i)) A colH P M hA hAs
    (fun d hd=>colH_pos hd) hP herr
  have hm := physical_diagonal_bound R S W prod N K U hs hw hθ E M ε hM hE hU' hrow (hden.trans_le hden') hgram
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  rw [reflected_mass c hN hK hKU hα]
  change (α*((N:ℝ)/6)*trueMass S W)/(((N:ℝ)/6)*V N c.z)≤_
  rw [show (α*((N:ℝ)/6)*trueMass S W)/(((N:ℝ)/6)*V N c.z)=α/V N c.z*trueMass S W by
      field_simp [hn.ne',(V_pos N c.z).ne']]
  refine (mul_le_mul_of_nonneg_left hm (div_nonneg hα.le (V_pos N c.z).le)).trans ?_
  have hdenG : 0<G*(1-2*ε*(1+D/M)) := mul_pos hG hden
  have hp : 0≤ M+D := by linarith only [hM,hm0,hmean]
  have h :=div_le_div₀ hp (add_le_add_right hmean M) hdenG (mul_le_mul_of_nonneg_left hden' hG.le)
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hα.le (V_pos N c.z).le)).trans_eq ?_
  change α/V N c.z*((M+D)/(G*(1-2*ε*(1+D/M))))=α/(V N c.z*G)*((M+D)/(1-2*ε*(1+D/M)))
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Second.Frames

