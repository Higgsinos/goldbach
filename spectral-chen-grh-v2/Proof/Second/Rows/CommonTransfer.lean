import Second.Rows.ActualArithmetic
import Second.Rows.Majorant
import Second.Rows.Ordered

/-! Returning the common normalized progression moments to the scalar
row measurements, without paying the same deleted rows separately for
each prime modulus. -/
noncomputable section
namespace Second.Rows

open Finset Real
open scoped Classical

theorem F_abs_le_one {h : ℝ} {k : ℕ} (hh : 64 ≤ h) :
    |lowF (h*k)| ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,low_zero]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hs : 64 ≤ h*k := hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
    have hs0 : 0 ≤ h*k := by linarith
    have h1 : 0 ≤ h*k-1 := by linarith
    have hd : 0 < 1+16*(h*k)*(h*k-1)*(h*k-1/2)^2 := by positivity
    have hsq : (1:ℝ) ≤ (h*k-1/2)^2 := by
      have := pow_le_pow_left₀ zero_le_one (show (1:ℝ) ≤ h*k-1/2 by linarith) 2
      simpa using this
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 16*(h*k)*(h*k-1) by positivity)
    have hden : h*k-1 ≤ 1+16*(h*k)*(h*k-1)*(h*k-1/2)^2 := by
      have h := mul_nonneg h1 (show 0 ≤ 16*(h*k)-1 by linarith)
      nlinarith only [hmul,h]
    unfold lowF
    rw [abs_div,abs_of_pos hd,abs_of_nonpos (by linarith : 1-h*k ≤ 0)]
    exact (div_le_one hd).mpr (by linarith)

theorem V_abs_le_one {h : ℝ} {k : ℕ} (hh : 64 ≤ h) :
    |lowV (h*k)| ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,low_zero]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hs : 64 ≤ h*k := hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
    obtain ⟨_,hl,hn⟩ := low_large hs
    rw [abs_of_nonpos hn.le]
    have hpow := pow_le_pow_left₀ zero_le_one (show (1:ℝ) ≤ h*k by linarith) 4
    have hp : 1/(576*(h*k)^4) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith only [hpow]
    linarith

def Jraw (m : ℕ) (θ Z M Y : ℝ) : ℝ :=
  cPlus θ*ellC m Z M+cMinus θ*ellB m M Y+squareTrace m θ Z M Y

theorem Jraw_sum {m : ℕ} {θ Z M Y : ℝ} (hZM : Z ≤ M) (hMY : M ≤ Y) :
    cPlus θ*ellC m Z M+cMinus θ*ellB m M Y =
      ∑ q ∈ (above m Z), factorCost θ M Y q := by
  have h :
      ∑ q ∈ above m Z, factorCost θ M Y q =
      ∑ q ∈ m.primeFactors,
        ((if Z < Real.log q ∧ Real.log q ≤ M then cPlus θ else 0)+
         (if M < Real.log q ∧ Real.log q ≤ Y then cMinus θ else 0)) := by
    unfold above
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    unfold factorCost
    by_cases h1 : Real.log q ≤ Z
    · simp [not_lt.mpr h1,not_lt.mpr (h1.trans hZM)]
    by_cases h2 : Real.log q ≤ M
    · simp [not_le.mp h1,h2,not_lt.mpr h2]
    by_cases h3 : Real.log q ≤ Y
    · simp [not_le.mp h1,h2,not_le.mp h2,h3]
    · simp [not_le.mp h1,h2,h3]
  rw [h]
  unfold ellC ellB bandC bandB
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  split_ifs <;> ring

theorem Jraw_bound {m : ℕ} {θ Z M Y : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hZM : Z ≤ M) (hMY : M ≤ Y) :
    0 ≤ Jraw m θ Z M Y ∧ Jraw m θ Z M Y ≤ (ellC m Z M:ℝ)+ellB m M Y+ellH m Y := by
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  have hP := (parameter_bounds ht hu).1
  have hM := (parameter_bounds ht hu).2.1
  constructor
  · unfold Jraw
    positivity
  · have hsub : squareCoordinates m Z ⊆ above m Z := by
      intro q hq
      obtain ⟨hq,hZ,hd⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,hZ⟩
    have hsq : squareTrace m θ Z M Y ≤ ∑ q ∈ above m Z, (1-factorCost θ M Y q) :=
      sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => sub_nonneg.mpr (factorCost_bounds ht hu q).2
    have hpart := factor_partition m hZM hMY
    have hcard : (above m Z).card = ellC m Z M+ellB m M Y+ellH m Y := by
      have hp := card_filter_add_card_filter_not (s:=m.primeFactors) (fun q => Real.log q ≤ Z)
      unfold K low at hpart
      have he : above m Z = m.primeFactors.filter (fun q : ℕ => ¬Real.log q ≤ Z) := by
        unfold above
        apply filter_congr
        intro q hq
        exact not_le.symm
      rw [he]
      omega
    unfold Jraw
    rw [Jraw_sum hZM hMY]
    calc
      _ ≤ (∑ q ∈ above m Z, factorCost θ M Y q) +
          (∑ q ∈ above m Z, (1-factorCost θ M Y q)) := add_le_add le_rfl hsq
      _ = ((above m Z).card:ℝ) := by rw [← sum_add_distrib]; simp
      _ = _ := by exact_mod_cast hcard

def starProgression (N : ℕ) (Z : ℝ) (Q : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range N, if Q ∣ N-t then starWeight N Z t*f t else 0

theorem trace_to_starProgression {N Q : ℕ} {Z : ℝ} (hN : Even N) (u : ℕ → ℝ) :
    Second.Flow.trace (ActualDensity.r Z) (fun s =>
      ActualDensity.actual N Z Q s * u (ActualDensity.activeCount N Z s)) =
      ((Q.totient:ℝ)/((N:ℝ)/6))*starProgression N Z Q (fun t => u (K (N-t) Z)) := by
  rw [ActualDensity.true_star_trace N Z Q hN u]
  unfold starProgression
  rw [mul_sum]
  apply sum_congr rfl
  intro t ht
  unfold ActualDensity.normWeight
  by_cases hd : Q ∣ N-t
  · rw [ite_eq_left hd,ite_eq_left hd,star_modulus_eq (mem_range.mp ht).le hd]
    ring
  · simp [hd]

def Cell.starAverage {N : ℕ} (c : Cell N) (f : ℕ → ℝ) : ℝ :=
  (∑ t ∈ range N, starWeight N c.Z t*f t)/c.Bstar

def Cell.starNormProgression {N : ℕ} (c : Cell N) (f : ℕ → ℝ) (Q : ℕ) : ℝ :=
  starProgression N c.Z Q f/c.Bstar

theorem starProgression_one (N : ℕ) (Z : ℝ) (f : ℕ → ℝ) :
    starProgression N Z 1 f = ∑ t ∈ range N, starWeight N Z t*f t := by
  simp [starProgression]

theorem true_star_error {N : ℕ} (c : Cell N) (hN : 0 < N) (h53 : log 53 ≤ c.Z)
    {A : ℝ} (hA : 0 ≤ A) (f : ℕ → ℝ) (hf : ∀ t ∈ range N, |f t| ≤ A) :
    |c.average f-c.starAverage f| ≤
      A*(log N/4)*((Nat.sqrt N:ℝ)+exp c.Z+1)/c.Bstar := by
  unfold Cell.average Cell.starAverage
  rw [← sub_div,abs_div,abs_of_pos c.positiveNorm]
  exact div_le_div_of_nonneg_right (restoration_observable hN h53 hA f hf) c.positiveNorm.le

theorem normalized_restoration_bound {N : ℕ} {Z v A : ℝ} (hN : 0 < N)
    (hZ : Z ≤ log N/10) (hv : 0 < v) (hA : 0 ≤ A) :
    A*(log N/4)*((Nat.sqrt N:ℝ)+exp Z+1)/((N:ℝ)*v/6) ≤
      A*(3*log N/(2*v))*(exp (-log N/2)+exp (-9*log N/10)+exp (-log N)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hsq : ((Nat.sqrt N:ℝ)) ≤ exp (log N/2) := by
    have hsq' : ((Nat.sqrt N:ℝ))^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have heq : (exp (log N/2))^2 = N := by rw [pow_two,← exp_add,add_halves,exp_log hn]
    have h1 : 0 ≤ (Nat.sqrt N:ℝ) := by positivity
    nlinarith only [hsq',heq,sq_nonneg ((Nat.sqrt N:ℝ)-exp (log N/2)),exp_pos (log N/2),h1]
  have hE := exp_le_exp.mpr hZ
  have hsum : (Nat.sqrt N:ℝ)+exp Z+1 ≤ exp (log N/2)+exp (log N/10)+1 := by linarith
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A*(log N/4))) (by positivity))
  apply le_of_eq
  have h1 : exp (log N/2)/(N:ℝ) = exp (-log N/2) := by
    calc
      _ = exp (log N/2)/exp (log N) := by rw [exp_log hn]
      _ = _ := by rw [← exp_sub]; congr 1 <;> ring
  have h2 : exp (log N/10)/(N:ℝ) = exp (-9*log N/10) := by
    calc
      _ = exp (log N/10)/exp (log N) := by rw [exp_log hn]
      _ = _ := by rw [← exp_sub]; congr 1 <;> ring
  have h3 : 1/(N:ℝ) = exp (-log N) := by rw [exp_neg,exp_log hn,one_div]
  rw [← h1,← h2,← h3]
  field_simp [hn.ne',hv.ne']
  <;> ring

end Second.Rows



