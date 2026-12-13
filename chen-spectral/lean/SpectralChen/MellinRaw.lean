import SpectralChen.MellinSeries
import Mathlib.Data.Nat.Totient

/-!
# Factorizations of the original two kernels

No factor of either raw kernel is inverted. In particular these formulas
are valid at zeros of a local factor away from the modulus.
-/

noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def Bp (p : ℕ) (u v : ℂ) := B (phase p u) (phase p v)
def raw₁ (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + Bp p u v / ((p:ℂ)-1)
def raw₂ (N : ℕ) (u v z w : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + (Bp p u v + Bp p z w) / p

def K₁ (N : ℕ) (u v : ℂ) := ∏' p, raw₁ N u v p
def K₂ (N : ℕ) (u v z w : ℂ) :=
  (N.totient : ℂ)/N * ∏' p, raw₂ N u v z w p

variable {N : ℕ} {u v z w : ℂ}

theorem Kernel.residue_product {k : Kernel} (h : k.Valid) (hN : N ≠ 0) (he : 2 ∣ N) :
    HasProd (fun p : Nat.Primes => if p.val ∣ N then k.excluded p else k.away p)
      (k.residue N) := by
  apply ((primes_of_modulus hN (fun p => k.excluded p)).mul
    (Kernel.term_multipliable h (fun p => p ∣ N)).hasProd).congr_fun
  intro p
  by_cases hp : p.val ∣ N
  · simp [Kernel.term,hp]
  · have hodd : 2 < p.val := lt_of_le_of_ne p.prop.two_le (by rintro hh; exact hp (hh ▸ he))
    simp [Kernel.term,hp,hodd]

lemma prime_odd {p : Nat.Primes} (he : 2 ∣ N) (hp : ¬p.val ∣ N) : 2 < p.val :=
  lt_of_le_of_ne p.prop.two_le (by rintro hh; exact hp (hh ▸ he))

lemma recast {p : Nat.Primes} (b : ℂ) :
    ((1/(p:ℝ):ℝ):ℂ)*b/(1-((1/(p:ℝ):ℝ):ℂ)) = b/((p:ℂ)-1) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp,div_div_eq_mul_div]
  congr 1
  field_simp

theorem single_product (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (raw₁ N u v)
      ((Kernel.single u v).residue N * Z u v * (singularSeries N : ℂ)) := by
  have hr := Kernel.residue_product (k := .single u v) ⟨hu.le,hv.le⟩ hN he
  apply ((hr.mul (Z_product hu hv)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · simp only [raw₁,seriesFactor,hp,ite_true,Kernel.excluded,h.A_cancel,
      mul_inv_cancel₀ h.one_sub_ne]
  · have ht : 1/(p:ℝ) ≤ 1/3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast prime_odd he hp)
    simp only [raw₁,Bp,seriesFactor,hp,ite_false,Kernel.away,h.R₁_cancel ht,recast]

theorem K₁_eq (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re) :
    K₁ N u v = (Kernel.single u v).residue N * Z u v * (singularSeries N : ℂ) :=
  (single_product hN he hu hv).tprod_eq

def tot (N : ℕ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1-(p:ℂ)⁻¹ else 1

theorem tot_product (hN : N ≠ 0) : HasProd (tot N) ((N.totient:ℂ)/N) := by
  have h := congrArg (fun q : ℚ => (q : ℂ)) (Nat.totient_eq_mul_prod_factors N)
  push_cast at h
  rw [h,mul_div_cancel_left₀ _ (show (N:ℂ) ≠ 0 by exact_mod_cast hN)]
  exact primes_of_modulus hN (fun p => 1-(p:ℂ)⁻¹)

lemma tot_ne (N : ℕ) (p : Nat.Primes) : tot N p ≠ 0 := by
  unfold tot
  split
  · have h := (phase_local p.prop.two_le (u := 0) (v := 0) (by simp) (by simp)).one_sub_ne
    simpa using h
  · exact one_ne_zero

theorem double_product (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    HasProd (fun p => raw₂ N u v z w p * tot N p)
      ((Kernel.double u v z w).residue N * Z u v * Z z w * (singularSeries N : ℂ)) := by
  have hr := Kernel.residue_product (k := .double u v z w)
    ⟨hu.le,hv.le,hz.le,hw.le⟩ hN he
  apply (((hr.mul (Z_product hu hv)).mul (Z_product hz hw)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  have g := phase_local p.prop.two_le hz.le hw.le
  by_cases hp : p.val ∣ N
  · simp only [raw₂,tot,seriesFactor,hp,ite_true,Kernel.excluded,one_mul]
    rw [mul_right_comm _ (A _ (phase _ z) _),h.A_cancel,mul_assoc _ (A _ (phase _ z) _),
      g.A_cancel,mul_assoc,mul_inv_cancel₀ h.one_sub_ne,mul_one]
    simp
  · have ht : 1/(p:ℝ) ≤ 1/3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast prime_odd he hp)
    simp only [raw₂,tot,Bp,seriesFactor,hp,ite_false,Kernel.away,h.R₂_cancel g ht,mul_one]
    simp [div_eq_mul_inv,mul_comm]

theorem K₂_eq (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    K₂ N u v z w = (Kernel.double u v z w).residue N * Z u v * Z z w *
      (singularSeries N : ℂ) := by
  have h : (N.totient:ℂ)/N ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)).ne')
    (by exact_mod_cast hN)
  have hc := (double_product hN he hu hv hz hw).div₀ (tot_product hN) h
  have heq := hc.congr_fun (g := raw₂ N u v z w)
    (fun p => (mul_div_cancel_right₀ _ (tot_ne N p)).symm)
  rw [K₂,heq.tprod_eq,mul_div_cancel₀ _ h]

end SpectralChen.Mellin
