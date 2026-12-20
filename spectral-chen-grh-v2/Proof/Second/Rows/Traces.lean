import Second.Rows.Response
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Paired trace formulas for the two resolvents. The squared nonzero
eigenvalues are recorded once per positive member of each alternating pair. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped BigOperators

def cPlus (θ : ℝ) : ℝ := 1/2+θ
def cMinus (θ : ℝ) : ℝ := 1/2-θ
def deltaSq (θ : ℝ) : ℝ := 8*θ/(1+4*θ)
def epsilonSq (θ : ℝ) : ℝ := θ/(1-θ)
def kappa (θ : ℝ) : ℝ := cPlus θ * deltaSq θ / 2

def pairMass {ι : Type*} (s : Finset ι) (x : ι → ℝ) := ∑ j ∈ s, x j

def correctionCTrace {ι : Type*} (θ : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ j ∈ s, 2*cPlus θ*deltaSq θ*x j/(4-deltaSq θ*x j)

def correctionBTrace (θ D : ℝ) : ℝ :=
  2*cMinus θ*epsilonSq θ*D/(1-epsilonSq θ*D)

def traceC {ι : Type*} (θ : ℝ) (ell : ℕ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  cPlus θ * ell - correctionCTrace θ s x

def traceB (θ : ℝ) (ell : ℕ) (D : ℝ) : ℝ :=
  cMinus θ * ell + correctionBTrace θ D

theorem parameter_bounds {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    0 ≤ cPlus θ ∧ 0 ≤ cMinus θ ∧ 0 ≤ deltaSq θ ∧
    0 ≤ epsilonSq θ ∧ 0 ≤ kappa θ := by
  have hd : 0 ≤ deltaSq θ := by unfold deltaSq; positivity
  have he : 0 ≤ epsilonSq θ := by unfold epsilonSq; exact div_nonneg ht (by linarith)
  have hc : 0 ≤ cPlus θ := by unfold cPlus; linarith
  exact ⟨hc, by unfold cMinus; linarith, hd, he, by unfold kappa; positivity⟩

theorem delta_mass {ι : Type*} {θ : ℝ} {s : Finset ι} {x : ι → ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hD : deltaSq θ * pairMass s x ≤ 896/1000) :
    ∀ j ∈ s, deltaSq θ * x j ≤ 896/1000 := by
  intro j hj
  have h := single_le_sum hx hj
  exact (mul_le_mul_of_nonneg_left h (parameter_bounds ht hu).2.2.1).trans hD

theorem traceC_correction_bounds {ι : Type*} {θ : ℝ} {s : Finset ι} {x : ι → ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hD : deltaSq θ * pairMass s x ≤ 896/1000) :
    kappa θ * pairMass s x ≤ correctionCTrace θ s x ∧
    correctionCTrace θ s x ≤ (13/10)*kappa θ * pairMass s x ∧
    correctionCTrace θ s x ≤ (29/100) := by
  obtain ⟨hP,_,hd,_,hk⟩ := parameter_bounds ht hu
  have hterm (j) (hj : j ∈ s) : 0 ≤ deltaSq θ*x j := mul_nonneg hd (hx j hj)
  have hcap : ∀ j ∈ s, deltaSq θ*x j ≤ 896/1000 := delta_mass ht hu hx hD
  have hden (j) (hj : j ∈ s) : 0 < 4-deltaSq θ*x j := by linarith [hcap j hj]
  have hlo : kappa θ * pairMass s x ≤ correctionCTrace θ s x := by
    unfold correctionCTrace pairMass
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    apply (le_div_iff₀ (hden j hj)).2
    unfold kappa
    have h := mul_nonneg hP (sq_nonneg (deltaSq θ*x j))
    nlinarith only [h]
  have hupper :
      correctionCTrace θ s x ≤ (2*cPlus θ/(4-896/1000))*deltaSq θ*pairMass s x := by
    unfold correctionCTrace pairMass
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [show 2*cPlus θ/(4-896/1000)*deltaSq θ*x j =
      (2*cPlus θ*deltaSq θ*x j)/(4-896/1000) by ring]
    have hj0 := hx j hj
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [hcap j hj]
  have hconst : (2*cPlus θ/(4-896/1000))*deltaSq θ ≤ (13/10)*kappa θ := by
    unfold kappa
    have h := mul_nonneg hP hd
    norm_num at *
    nlinarith only [h]
  have hmass : 0 ≤ pairMass s x := sum_nonneg hx
  have hbig := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*cPlus θ/(4-896/1000) by positivity)
  have hnum : (2*cPlus θ/(4-896/1000))* (896/1000) ≤ 29/100 := by
    unfold cPlus
    norm_num at *
    linarith
  refine ⟨hlo, hupper.trans (mul_le_mul_of_nonneg_right hconst hmass),?_⟩
  apply hupper.trans
  calc
    _ = (2*cPlus θ/(4-896/1000))*(deltaSq θ*pairMass s x) := by ring
    _ ≤ _ := hbig.trans hnum

theorem traceC_correction_rough {ι : Type*} {θ a : ℝ} {s : Finset ι} {x : ι → ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hx : ∀ j ∈ s, 0 ≤ x j)
    (ha : deltaSq θ * pairMass s x ≤ a) (ha4 : a < 4) :
    correctionCTrace θ s x ≤ 2*cPlus θ * deltaSq θ * pairMass s x/(4-a) := by
  have ⟨hP,_,hd,_,_⟩ := parameter_bounds ht hu
  unfold correctionCTrace pairMass
  rw [mul_sum]
  rw [show (∑ j ∈ s, 2*cPlus θ*deltaSq θ*x j)/(4-a) =
    ∑ j ∈ s, (2*cPlus θ*deltaSq θ*x j)/(4-a) by simp only [div_eq_mul_inv, sum_mul]]
  refine sum_le_sum fun j hj => ?_
  have hj' : deltaSq θ*x j ≤ a := (mul_le_mul_of_nonneg_left (single_le_sum hx hj) hd).trans ha
  have hj0 := hx j hj
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem traceC_small_dimension {ι : Type*} {θ : ℝ} {s : Finset ι} {x : ι → ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hD : pairMass s x ≤ 1) :
    1 ≤ traceC θ 2 s x := by
  obtain ⟨hP,_,hd,_,_⟩ := parameter_bounds ht hu
  have hd4 : deltaSq θ < 4 := by
    unfold deltaSq
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hdD : deltaSq θ * pairMass s x ≤ deltaSq θ :=
    mul_le_of_le_one_right hd hD
  have hc := traceC_correction_rough ht hu hx hdD hd4
  have hupper : correctionCTrace θ s x ≤ 2*cPlus θ*deltaSq θ/(4-deltaSq θ) := by
    refine hc.trans ((div_le_div_iff_of_pos_right (by linarith : 0 < 4-deltaSq θ)).2 ?_)
    exact mul_le_of_le_one_right (by positivity) hD
  have he : 2*cPlus θ*deltaSq θ/(4-deltaSq θ) = 2*θ := by
    have he0 : 1+4*θ ≠ 0 := by positivity
    have he1 : 4-deltaSq θ ≠ 0 := by linarith
    apply (div_eq_iff he1).2
    unfold cPlus deltaSq
    field_simp [he0]
    <;> ring
  rw [he] at hupper
  unfold traceC cPlus
  push_cast
  linarith

theorem traceC_zero_mass {ι : Type*} {θ : ℝ} {s : Finset ι} {x : ι → ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hD : pairMass s x = 0) (ell : ℕ) :
    traceC θ ell s x = cPlus θ*ell := by
  have hh : deltaSq θ*pairMass s x ≤ 896/1000 := by rw [hD, mul_zero]; norm_num
  obtain ⟨hl,hu',_⟩ := traceC_correction_bounds ht hu hx hh
  rw [hD, mul_zero] at hl hu'
  unfold traceC
  linarith

theorem traceB_correction_bounds {θ D : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hD : 0 ≤ D)
    (hd : epsilonSq θ*D ≤ 55/10000) :
    0 ≤ correctionBTrace θ D ∧ correctionBTrace θ D ≤ (503/500)*θ*D := by
  have ⟨_,hm,_,he,_⟩ := parameter_bounds ht hu
  have hden : 0 < 1-epsilonSq θ*D := by linarith
  constructor
  · unfold correctionBTrace; positivity
  · unfold correctionBTrace
    apply (div_le_iff₀ hden).2
    have h1 : 2*cMinus θ*epsilonSq θ ≤ θ := by
      unfold epsilonSq cMinus
      rw [show 2*(1/2-θ)*(θ/(1-θ)) = (2*(1/2-θ)*θ)/(1-θ) by ring]
      apply (div_le_iff₀ (by linarith : 0 < 1-θ)).2
      nlinarith [sq_nonneg θ]
    have h2 := mul_le_mul_of_nonneg_right h1 hD
    have h3 := mul_le_mul_of_nonneg_left (show (9945/10000:ℝ) ≤ 1-epsilonSq θ*D by linarith)
      (show 0 ≤ (503/500:ℝ)*θ*D by positivity)
    have h4 : θ*D ≤ (503/500)*θ*D*(9945/10000) := by
      nlinarith only [mul_nonneg ht hD]
    exact h2.trans (h4.trans h3)

theorem traceB_one_mass {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    correctionBTrace θ 1 = θ := by
  have h1 : 1-θ ≠ 0 := by linarith
  have h2 : 1-2*θ ≠ 0 := by linarith
  have h3 : 1-epsilonSq θ*1 ≠ 0 := by
    unfold epsilonSq
    intro h
    have h4 : θ/(1-θ) = 1 := by linarith
    have h5 := (div_eq_iff h1).mp h4
    linarith
  unfold correctionBTrace
  apply (div_eq_iff h3).2
  unfold cMinus epsilonSq
  field_simp [h1]
  <;> ring

theorem traceB_zero_mass (θ : ℝ) : correctionBTrace θ 0 = 0 := by
  simp [correctionBTrace]

end Second.Rows



