import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pole of the two-variable Mellin quotient

Factoring out the simple pole before taking a ratio also gives a limit
along any moving frequencies for which all the shifts tend to zero.
-/

noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def Z (u v : ℂ) : ℂ :=
  riemannZeta (1 + (u + v)) / (riemannZeta (1 + u) * riemannZeta (1 + v))

def pole (u : ℂ) : ℂ := u * riemannZeta (1 + u)

theorem pole_limit {ι : Type*} {l : Filter ι} {u : ι → ℂ}
    (hu : Tendsto u l (𝓝 0)) (hne : ∀ᶠ i in l, u i ≠ 0) :
    Tendsto (fun i => pole (u i)) l (𝓝 1) := by
  have h : Tendsto (fun i => 1 + u i) l (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hu.const_add 1, ?_⟩
    filter_upwards [hne] with i hi
    simpa using hi
  simpa [Function.comp_def,pole] using riemannZeta_residue_one.comp h

theorem ratio_limit {ι : Type*} {l : Filter ι} {u v : ι → ℂ}
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0))
    (hne : ∀ᶠ i in l, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i ≠ 0) :
    Tendsto (fun i => Z (u i) (v i) * (u i + v i) / (u i * v i)) l (𝓝 1) := by
  have ha := pole_limit hu (hne.mono fun _ h => h.1)
  have hb := pole_limit hv (hne.mono fun _ h => h.2.1)
  have hab := pole_limit (show Tendsto (fun i => u i + v i) l (𝓝 0) by
    simpa using hu.add hv) (hne.mono fun _ h => h.2.2)
  have h := hab.div (ha.mul hb) (by simp)
  rw [one_mul,div_one] at h
  apply h.congr'
  filter_upwards with i
  rw [Pi.div_apply]
  simp only [pole,Z,div_eq_mul_inv,mul_inv_rev]
  ring

theorem center {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : Tendsto L l atTop)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hs : z+w ≠ 0) :
    Tendsto (fun i => (L i : ℂ) * Z (z/L i) (w/L i)) l (𝓝 (z*w/(z+w))) := by
  have ht (a : ℂ) : Tendsto (fun i => a / (L i : ℂ)) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).ofReal.const_mul a
    simpa [Function.comp_def,div_eq_mul_inv] using h
  have hn : ∀ᶠ i in l, (L i : ℂ) ≠ 0 := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    exact_mod_cast hi.ne'
  have h := ratio_limit (ht z) (ht w) (by
    filter_upwards [hn] with i hi
    rw [← add_div]
    exact ⟨div_ne_zero hz hi, div_ne_zero hw hi, div_ne_zero hs hi⟩)
  apply (show Tendsto _ _ (𝓝 (z*w/(z+w))) by
    simpa only [one_mul] using h.mul_const (z*w/(z+w))).congr'
  filter_upwards [hn] with i hi
  rw [← add_div]
  field_simp

end SpectralChen.Mellin
