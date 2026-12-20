import Second.Frames.MiddleDelta
import Second.Frames.MiddleConstants
import Second.Rows.Reflection

/-! Read the middle diagonal price on the actual reflected qHH row.
The two arithmetic inputs are the directed triple moment sum and the
complete column mass. All character and physical operations are internal. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

variable (c : Cell)

theorem middle_long_units {N U : ℕ} (hz : 5≤ c.z) (hlo : c.Z≤ c.lo) (hU : (U:ℝ)≤ exp c.lo)
    {d e : Finset ℕ} (hd : d∈labels 15 N U) (he : e∈labels 15 N U) :
    ∀ r∈c.long,r.Coprime (15*level (d∪e)) := by
  intro r hr
  have hp :=(mem_filter.mp hr).2.1
  have hgt :=c.long_gt hr
  have hp5 : 5<r := by exact_mod_cast (hz.trans_lt ((exp_le_exp.mpr hlo).trans_lt hgt))
  have hpU : U<r := by exact_mod_cast hU.trans_lt hgt
  rw [Nat.coprime_mul_iff_right]
  refine ⟨?_,?_⟩
  · apply hp.coprime_iff_not_dvd.mpr
    intro h
    rw [show (15:ℕ)=3*5 by decide,hp.dvd_mul] at h
    rcases h with h|h
    · have he:=(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      omega
    · have he:=(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      omega
  · unfold level
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    have h : q.Prime ∧ q≤ U := by
      rcases mem_union.mp hq with hq|hq
      · exact ⟨(prime_mem_label hd hq).1,(prime_mem_label hd hq).2.2.2⟩
      · exact ⟨(prime_mem_label he hq).1,(prime_mem_label he hq).2.2.2⟩
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    have he := (Nat.prime_dvd_prime_iff_eq hp h.1).mp hdiv
    omega

def middleA (c : Cell) (a : ℝ) (r : MiddleConstants) (σ : ℝ) (d e : Finset ℕ) :=
    singleWeight d e*middleGramMajor c.b a r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 σ r.beta (c.b-2*c.Y) (level (d∪e))

def middleDeltaBound (c : Cell) (a : ℝ) (r : MiddleConstants) (σ : ℝ) (N U : ℕ) :=
    ∑ g∈labels 15 N U,∑ j∈(labels 15 N U).filter (fun j=>level g*level j≤ U),
    ∑ k∈(labels 15 N U).filter (fun k=>level g*level k≤ U),phiWeight g*phiWeight j*phiWeight k*
      splitMajor c.b a r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 σ r.beta (c.b-2*c.Y) (level g*level j*level k)

theorem middle_reflected_actual {N U : ℕ} (hN : 0<N) (hU : 15≤ U) {a M D σ : ℝ}
    (ha : a≤ log N) (hz : 5≤ c.z) (hlo : c.Z≤ c.lo) (hU' : (U:ℝ)≤ exp c.lo)
    (hM : 0<M) (hσ : 0≤σ) (r : MiddleConstants) (hr : r.checked)
    (hT : ∀ m,c.T5 m r.J r.B)
    (hprincipal : c.L N (fun _=>1)≤(N:ℝ)/6*M)
    (hshort : SpectralChen.Intervals.Fourier.mass (c.short N)≤σ)
    (hspace : SpectralChen.Intervals.Fourier.spacing (c.short N) c.Q≤ r.beta*exp (c.b-2*c.Y))
    (hΔ : middleDeltaBound c a r σ N U / columnMass (labels 15 N U) colH≤ D)
    (hden : 0<1-2*(1/(c.z-1))*(1+D/M)) :
    c.L N (reflectedPrime N U)/(((N:ℝ)/6)*V N c.z)≤
      (baseAlpha halfBase N/(V N c.z*columnMass (labels 15 N U) colH))*((M+D)/(1-2*(1/(c.z-1))*(1+D/M))) := by
  obtain ⟨hB,hJ,hβ,h2,h4,h2',h4'⟩:=hr.1
  obtain ⟨hm2,hm4,hm2',hm4'⟩:=r.moments hr
  have hb:=c.bpos
  have hA (d e : Finset ℕ) (_hd : d∈labels 15 N U) (_he : e∈labels 15 N U) : 0≤ middleA c a r σ d e := by
    unfold middleA
    have hS : 0 ≤ singleWeight d e := by unfold singleWeight colH; exact prod_nonneg fun _ _=>by unfold localH; positivity
    exact mul_nonneg hS (middleGramMajor_nonneg hb.le hJ h2 h2' _)
  have hAs (d e : Finset ℕ) : middleA c a r σ d e=middleA c a r σ e d := by
    unfold middleA singleWeight
    rw [union_comm d e,inter_comm d e]
  have hP : ∀ d∈labels 15 N U,principalOrdered c N d≤ M := by
    intro d hd
    apply principalOrdered_le
    exact (div_le_iff₀ (by positivity : 0<(N:ℝ)/6)).mpr (by simpa [mul_comm] using hprincipal)
  have herr (d e : Finset ℕ) (hd : d∈labels 15 N U) (he : e∈labels 15 N U) :
      |gram (c.sample N) (maskedWeight c N 15 (baseAlpha halfBase N)) (fun d i=>column N d (prod i)) d e-
        (if d=e then principalOrdered c N d else 0)|≤ middleA c a r σ d e := by
    have h:=middle_joint_bound c hN hd he (by linarith) ha hB hJ h2 h4 h2' h4' hσ hβ hm2 hm4 hm2' hm4'
      (compactF_units c N hz hlo) (middle_long_units c hz hlo hU' hd he) (hT _) (hT _) hshort hspace
    simpa only [jointGram,halfBase_level,middleA] using h
  have hmean : meanPrice (labels 15 N U) colH (rowPrice (labels 15 N U) (middleA c a r σ) colH)≤ D :=
    (middle_mean_bound hb.le hJ h2 h2' hσ hβ).trans hΔ
  exact ordered_physical_diagonal c hN (by decide) hU (by linarith) hU' (halfAlpha_pos N) hM
    (middleA c a r σ) (principalOrdered c N) hA hAs hP herr hmean hden

end
end Second.Frames

