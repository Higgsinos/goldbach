import SpectralChen.MellinLimit
import Mathlib.Data.Nat.Squarefree

/-!
# Forced local factors for a squarefree exceptional conductor

The product bound only needs a fixed positive power of decay. Squaring
gives this directly with a finite constant accounting for small primes.
-/

noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def forced (r : ℕ) (u v : ℂ) :=
  ∏ p ∈ r.primeFactors, star (1/p) (phase p u) (phase p v)

def forcedResidue (N r : ℕ) (u v : ℂ) :=
  (Kernel.single u v).part N *
    (Kernel.single u v).tail (fun p => p ∣ N ∨ p ∣ r) * forced r u v

def rawStar (N r : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ r then Bp p u v / ((p:ℂ)-1) else raw₁ N u v p

variable {N r : ℕ} {u v : ℂ}

lemma coprime_skip (hc : r.Coprime N) {p : ℕ} (hp : p.Prime) (hr : p ∣ r) : ¬p ∣ N := by
  intro h
  have ht : p ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hr h
  exact hp.ne_one (Nat.eq_one_of_dvd_one ht)

theorem forced_product (hN : N ≠ 0) (he : 2 ∣ N) (hr : r ≠ 0) (hc : r.Coprime N)
    (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (rawStar N r u v)
      (forcedResidue N r u v * Z u v * (singularSeries N : ℂ)) := by
  let k := Kernel.single u v
  have ha := primes_of_modulus hN (fun p => k.excluded p)
  have hb := (Kernel.term_multipliable (k := k) ⟨hu.le,hv.le⟩
    (fun p => p ∣ N ∨ p ∣ r)).hasProd
  have hd := primes_of_modulus hr (fun p => star (1/p) (phase p u) (phase p v))
  apply ((((ha.mul hb).mul hd).mul (Z_product hu hv)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · have hn : ¬p.val ∣ r := fun ht => coprime_skip hc p.prop ht hp
    simp only [rawStar,raw₁,k,Kernel.term,seriesFactor,hp,hn,ite_true,ite_false,
      true_or,not_true_eq_false,and_false,mul_one,Kernel.excluded,h.A_cancel,
      mul_inv_cancel₀ h.one_sub_ne]
  have hodd := prime_odd he hp
  have ht : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hodd)
  by_cases hn : p.val ∣ r
  · simp only [rawStar,Bp,k,Kernel.term,seriesFactor,hp,hn,ite_true,ite_false,
      or_true,not_true_eq_false,and_false,one_mul,h.star_cancel ht,recast]
  · simp only [rawStar,raw₁,Bp,k,Kernel.term,seriesFactor,hp,hn,hodd,ite_true,ite_false,
      or_self,not_false_eq_true,and_self,one_mul,mul_one,Kernel.away,h.R₁_cancel ht,recast]

def smallPrimeConstant := ∏ p ∈ Finset.range 5184, max 1 (5184/(p:ℝ))

theorem forced_bound (he : 2 ∣ N) (hr : Squarefree r) (hc : r.Coprime N)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖forced r u v‖^2 * r ≤ smallPrimeConstant := by
  rw [forced,norm_prod,← Finset.prod_pow]
  have heq : (r:ℝ) = ∏ p ∈ r.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hr]
  rw [heq,← Finset.prod_mul_distrib]
  let f (p : ℕ) := max 1 (5184/(p:ℝ))
  have h1 (p : ℕ) : 1 ≤ f p := le_max_left _ _
  have h0 (p : ℕ) : 0 ≤ f p := zero_le_one.trans (h1 p)
  calc
    _ ≤ ∏ p ∈ r.primeFactors, f p := by
      refine Finset.prod_le_prod₀ (by intros; positivity) ?_
      intro p hp
      have ht := Nat.prime_of_mem_primeFactors hp
      have hno := coprime_skip hc ht (Nat.dvd_of_mem_primeFactors hp)
      have hodd : 2 < p := lt_of_le_of_ne ht.two_le (by rintro hh; exact hno (hh ▸ he))
      have hpl : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hodd)
      have hpos : 0 < (p:ℝ) := by exact_mod_cast ht.pos
      apply le_trans _ (le_max_right _ _)
      calc
        _ ≤ (72*(1/(p:ℝ)))^2*p := by
          gcongr
          exact (phase_local ht.two_le hu hv).star_bound hpl
        _ = _ := by field_simp; ring
    _ = ∏ p ∈ r.primeFactors.filter (· < 5184), f p := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hn
      have hp' : (5184:ℝ) ≤ p := by
        exact_mod_cast not_lt.mp (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))
      exact max_eq_left ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp')
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => h0 p) (fun p _ _ => h1 p)


def KStar (N r : ℕ) (u v : ℂ) := ∏' p, rawStar N r u v p

lemma forced_norm (he : 2 ∣ N) (hr : Squarefree r) (hc : r.Coprime N)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖forced r u v‖ ≤ Real.sqrt (smallPrimeConstant / r) := by
  have h := forced_bound he hr hc hu hv
  have ht : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ ht).mpr h)

theorem KStar_limit {ι : Type*} {l : Filter ι} {n d : ι → ℕ}
    (h : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (he : ∀ᶠ i in l, 2 ∣ n i ∧ Squarefree (d i) ∧ (d i).Coprime (n i)) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ) *
      KStar (n i) (d i) (shift (n i) s) (shift (n i) t) / singularSeries (n i)) l (𝓝 0) := by
  let k (i : ι) := Kernel.single (shift (n i) s) (shift (n i) t)
  have hh : ∀ᶠ i in l, (k i).Small (Real.log (n i)) := (shift_small h s).and (shift_small h t)
  have ha := Kernel.part_limit h hh
  have hb := Kernel.tail_limit (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))
    hh (fun i p => p ∣ n i ∨ p ∣ d i)
  have hf : Tendsto (fun i => forced (d i) (shift (n i) s) (shift (n i) t)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hm : Tendsto (fun i => smallPrimeConstant/(d i:ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
    apply squeeze_zero' (g := fun i => Real.sqrt (smallPrimeConstant/(d i:ℝ)))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [he,hh] with i hi hk
      exact forced_norm hi.1 hi.2.1 hi.2.2 hk.1.1 hk.2.1
    · simpa using hm.sqrt
  have hc := (((ha.mul hb).mul hf).mul (shift_Z h s t))
  rw [mul_zero,zero_mul] at hc
  apply hc.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [KStar,(forced_product (by omega) hi.1 hi.2.1.ne_zero hi.2.2
    (shift_pos hn s) (shift_pos hn t)).tprod_eq,← mul_assoc _ _ (singularSeries _ : ℂ),
    mul_div_cancel_right₀ _ (series_ne _),forcedResidue]
  unfold k
  ring

end SpectralChen.Mellin
