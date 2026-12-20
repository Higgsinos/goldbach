import Second.Frames.MiddleFActual
import Second.Frames.MiddleCredit

/-! Price on the genuine row after the column normalization is canceled.
The active spectrum contributes the full scalar price, with the same
inactive mark credit as the ordinary side when the upper cutoff is below Y. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows

variable {N U : ℕ}

theorem middle_row_price (c : Second.Rows.Cell N) (d : Cell) {a M D σ G₀ v : ℝ} (hN : 0<N) (hU : 15≤U)
    (hZ : d.Z=c.Z) (hY : d.Y=c.Y) (hb : d.b=c.b) (hh : d.h=1/64)
    (ha : a≤log N) (hz : 5≤d.z) (hlo : d.Z≤d.lo) (hUl : (U:ℝ)≤exp d.lo)
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z))
    (hM : 0<M) (hD : 0≤D) (hσ : 0≤σ) (hG : 0<G₀) (hv : 0<v)
    (hG₀ : G₀≤columnMass (labels 15 1 U) colH) (hv₀ : v≤V 1 d.z)
    (r : MiddleConstants) (hr : r.checked) (hT : ∀ m,d.T5 m r.J r.B)
    (hprincipal : d.L N (fun _=>1)≤(N:ℝ)/6*M)
    (hshort : SpectralChen.Intervals.Fourier.mass (d.short N)≤σ)
    (hspace : SpectralChen.Intervals.Fourier.spacing (d.short N) d.Q≤ r.beta*exp (d.b-2*d.Y))
    (hΔ : middleDeltaBound d a r σ N U / columnMass (labels 15 N U) colH≤D)
    (hden : 0<1-2*(1/(d.z-1))*(1+D/M)) :
    c.F₃≤c.b*(U:ℝ)/c.Bstar+
      tailLoss N d.z U*(3*(M+D)/(8*v*G₀*(1-2*(1/(d.z-1))*(1+D/M)))) := by
  have hL:=middle_reflected_actual d hN hU ha hz hlo hUl hM hσ r hr hT hprincipal hshort hspace hΔ hden
  have ht:=middle_trace_ratio hN hz hv hv₀ hG hG₀
  have hc:=Second.Rows.Reflection.F₃_frame c d hZ hY hb U
  rw [add_div] at hc
  have he : d.z=exp c.Z := by simp [Cell.z,hZ]
  rw [←hZ,←show d.z=exp d.Z by rfl] at hB
  rw [hB] at hc
  have hmul:=mul_le_mul_of_nonneg_right ht (show 0≤(M+D)/(1-2*(1/(d.z-1))*(1+D/M)) by positivity)
  have h :=hL.trans hmul
  refine hc.trans ?_
  rw [hB]
  refine add_le_add_right (h.trans_eq ?_) _
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem middle_D_of_loss {N U : ℕ} (hN : 0<N) {G₀ D Δ : ℝ} (hG : 0<G₀) (hD : 0≤D)
    (hG₀ : G₀≤columnMass (labels 15 1 U) colH) (hΔ : Δ*divisorLoss N≤G₀*D) :
    Δ/columnMass (labels 15 N U) colH≤D := by
  have hprod : 0<divisorLoss N := by
    unfold divisorLoss
    apply prod_pos
    intro p hp
    have hp' : (5:ℝ)<p := by exact_mod_cast (middleDivisors_prime hp).2
    exact div_pos (by linarith) (by linarith)
  have hG₀' :=div_le_div_of_nonneg_right hG₀ hprod.le
  have hG1 :=hG₀'.trans (column_divisors_lower (U:=U) hN)
  have hGpos :=(div_pos hG hprod).trans_le hG1
  apply (div_le_iff₀ hGpos).mpr
  have hp :=mul_le_mul_of_nonneg_left hG1 hD
  have hh : Δ≤G₀*D/divisorLoss N := (le_div_iff₀ hprod).mpr hΔ
  refine hh.trans ?_
  convert hp using 1 <;> ring

end
end Second.Frames



