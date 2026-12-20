import Second.Rows.Classification
import Chen.Count.OmegaCount
import SpectralChen.Count.FactorCount

/-! Weighted comparison on the actual sample. The representation count
allows all prime squares, including those whose responses are nonpositive. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

def w (x : ℝ) : ℝ := x*(1-x)

def weight (N t : ℕ) : ℝ := Real.log t * w ((t:ℝ)/N)

def W (b x : ℝ) : ℝ := w x * (1-(x+x^2/2+x^3/3+x^4/4)/b)

def reflectedWeight (N t : ℕ) (b : ℝ) : ℝ := b * W b (((N-t:ℕ):ℝ)/N)

theorem weight_bounds {N t : ℕ} (ht : t ∈ sample N) :
    0 ≤ weight N t ∧ weight N t ≤ Real.log N/4 := by
  obtain ⟨hlt,hp,_,_,_⟩ := mem_sample.mp ht
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx0 : 0 ≤ (t:ℝ)/N := by positivity
  have hx1 : (t:ℝ)/N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hlt.le)
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hlog' : Real.log t ≤ Real.log N :=
    Real.strictMonoOn_log.monotoneOn (by simpa using hp.pos) hN (by exact_mod_cast hlt.le)
  have hw : 0 ≤ w ((t:ℝ)/N) := by unfold w; positivity
  have hw' : w ((t:ℝ)/N) ≤ 1/4 := by
    unfold w
    nlinarith [sq_nonneg ((t:ℝ)/N-1/2)]
  unfold weight
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ Real.log N * w ((t:ℝ)/N) := mul_le_mul_of_nonneg_right hlog' hw
    _ ≤ Real.log N * (1/4) := mul_le_mul_of_nonneg_left hw' (hlog.trans hlog')
    _ = _ := by ring

def legalRows (N : ℕ) : Finset ℕ :=
  (sample N).filter fun t => (N-t).primeFactorsList.length ≤ 2

theorem legalRows_subset (N : ℕ) :
    legalRows N ⊆ SignedReflection.omegaLayer N 1 ∪ SignedReflection.omegaLayer N 2 := by
  intro t ht
  obtain ⟨ht,h2⟩ := mem_filter.mp ht
  obtain ⟨hlt,hp,_,_,hm⟩ := mem_sample.mp ht
  have hpos : 0 < (N-t).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  simp only [SignedReflection.omegaLayer, mem_union, mem_filter, mem_range]
  by_cases h1 : (N-t).primeFactorsList.length = 1
  · exact Or.inl ⟨hlt,hp,hm,h1⟩
  · exact Or.inr ⟨hlt,hp,hm,by omega⟩

theorem legalRows_card (N : ℕ) :
    (legalRows N).card ≤ SignedReflection.Rj N 1 + SignedReflection.Rj N 2 :=
  (card_le_card (legalRows_subset N)).trans (card_union_le _ _)

theorem count_positive_imp_represents {N : ℕ}
    (h : 0 < SignedReflection.Rj N 1 + SignedReflection.Rj N 2) :
    SpectralChen.Represents N := by
  unfold SignedReflection.Rj at h
  have ⟨j,hj,hpos⟩ : ∃ j, (j = 1 ∨ j = 2) ∧
      0 < (SignedReflection.omegaLayer N j).card := by
    by_cases h1 : 0 < (SignedReflection.omegaLayer N 1).card
    · exact ⟨1,Or.inl rfl,h1⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
  obtain ⟨t,ht⟩ := card_pos.mp hpos
  obtain ⟨hlt,hp,hm,hlen⟩ := mem_filter.mp ht
  have hlen' : (N-t).primeFactorsList.length ≤ 2 := by omega
  exact ⟨t,hp,mem_range.mp hlt,(SpectralChen.partner_iff_length (by omega)).mpr hlen'⟩

/-- The hypotheses are just the cell geometry and the data of the measured
alternating spectra, one collection for each possible reflected argument. -/
structure Cell (N : ℕ) where
  Z : ℝ
  M : ℝ
  Y : ℝ
  b : ℝ
  θ : ℝ
  h : ℝ
  Bstar : ℝ
  positiveNorm : 0 < Bstar
  theta_nonneg : 0 ≤ θ
  theta_max : θ ≤ 11/5000
  Z_nonneg : 0 ≤ Z
  Z_le_M : Z ≤ M
  M_le_Y : M ≤ Y
  log_le_b : Real.log N ≤ b
  cut₁ : b ≤ Z+3*Y
  cut₂ : b ≤ 2*M+2*Y
  dim_bound : b ≤ 19*Z
  height_bound : 64 ≤ h
  mode : ∀ t : ℕ, ModeRow (N-t) Z M Y θ

namespace Cell
variable {N : ℕ} (c : Cell N)

def average (f : ℕ → ℝ) : ℝ := (∑ t ∈ sample N, weight N t * f t)/c.Bstar
def observed : ℝ := c.average (fun t => (c.mode t).value c.h)
def F₃ : ℝ :=
  (∑ t ∈ sample N, (reflectedWeight N t c.b)/4 * (fOrders (N-t) c.Z c.M c.Y))/c.Bstar
def G₃ : ℝ :=
  (∑ t ∈ sample N, (reflectedWeight N t c.b)/6 * (gOrders (N-t) c.Z c.M c.Y))/c.Bstar

def J (t : ℕ) : ℝ :=
  cPlus c.θ * ellC (N-t) c.Z c.M + cMinus c.θ * ellB (N-t) c.M c.Y + (c.mode t).ESq
def FF (t : ℕ) : ℝ := lowF (c.h*K (N-t) c.Z)
def VV (t : ℕ) : ℝ := lowV (c.h*K (N-t) c.Z)
def Cmass (t : ℕ) : ℝ := (c.mode t).DC
def Bmass (t : ℕ) : ℝ := (c.mode t).DB

theorem row_log {t : ℕ} (ht : t ∈ sample N) :
    Real.log (N-t:ℕ) < c.b := by
  obtain ⟨hlt,hp,_,_,hm⟩ := mem_sample.mp ht
  have hm' : (0:ℝ) < (N-t:ℕ) := by exact_mod_cast (show 0 < N-t by omega)
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlt' : ((N-t:ℕ):ℝ) < N := by exact_mod_cast (show N-t < N by have := hp.pos; omega)
  exact (Real.strictMonoOn_log hm' hN' hlt').trans_le c.log_le_b

theorem row_dim {t : ℕ} (ht : t ∈ sample N) :
    ellC (N-t) c.Z c.M + ellB (N-t) c.M c.Y + ellH (N-t) c.Y ≤ 18 :=
  upper_factor_dimension (mem_sample.mp ht).2.2.2.2 c.Z_nonneg
    c.Z_le_M c.M_le_Y (c.row_log ht) (by norm_num; exact c.dim_bound)

/-- Summing the weighted row comparison gives the ordinary counts. -/
theorem comparison (hmajor : ∀ t ∈ sample N, weight N t ≤ reflectedWeight N t c.b) :
    c.observed-(1+2*c.θ)*c.F₃-6*c.θ*c.G₃ ≤
      Real.log N * ((SignedReflection.Rj N 1 + SignedReflection.Rj N 2 : ℕ) : ℝ)/(4*c.Bstar) := by
  have hrow (t : ℕ) (ht : t ∈ sample N) :
      weight N t*(c.mode t).value c.h ≤
        (if (N-t).primeFactorsList.length ≤ 2 then Real.log N/4 else 0) +
        (1+2*c.θ)*(reflectedWeight N t c.b/4)*fOrders (N-t) c.Z c.M c.Y +
        6*c.θ*(reflectedWeight N t c.b/6)*gOrders (N-t) c.Z c.M c.Y := by
    have ⟨hw,hw'⟩ := weight_bounds ht
    have hv := hw.trans (hmajor t ht)
    have hF : 0 ≤ (1+2*c.θ)*(reflectedWeight N t c.b/4)*fOrders (N-t) c.Z c.M c.Y := by
      have := c.theta_nonneg
      positivity
    have hG : 0 ≤ 6*c.θ*(reflectedWeight N t c.b/6)*gOrders (N-t) c.Z c.M c.Y := by
      have := c.theta_nonneg
      positivity
    split_ifs with hlegal
    · have hcap := ((c.mode t).value_low c.theta_nonneg c.theta_max c.Z_le_M
            c.M_le_Y (c.row_dim ht) c.height_bound).1
      have h := mul_le_mul_of_nonneg_left hcap hw
      linarith only [h,hw',hF,hG]
    · have h := row_price (c.mode t) c.theta_nonneg c.theta_max c.Z_nonneg c.Z_le_M
        c.M_le_Y (c.row_dim ht) (mem_sample.mp ht).2.2.2.2 c.height_bound (c.row_log ht)
        c.cut₁ c.cut₂ hw (hmajor t ht) (by omega)
      linarith only [h]
  have hsum := sum_le_sum (s := sample N) hrow
  simp only [sum_add_distrib, mul_assoc, ← mul_sum] at hsum
  have hlegal : (∑ t ∈ sample N, if (N-t).primeFactorsList.length ≤ 2 then Real.log N/4 else 0)
      ≤ Real.log N/4 * ((SignedReflection.Rj N 1 + SignedReflection.Rj N 2 : ℕ):ℝ) := by
    rw [← sum_filter]
    change (∑ t ∈ legalRows N, Real.log N/4) ≤ _
    simp only [sum_const,nsmul_eq_mul]
    have hNN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hC : ((legalRows N).card:ℝ) ≤
        ((SignedReflection.Rj N 1 + SignedReflection.Rj N 2 : ℕ):ℝ) := by exact_mod_cast legalRows_card N
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  have htotal :
      (∑ t ∈ sample N, weight N t*(c.mode t).value c.h) -
      (1+2*c.θ)*(∑ t ∈ sample N, reflectedWeight N t c.b/4*fOrders (N-t) c.Z c.M c.Y) -
      6*c.θ*(∑ t ∈ sample N, reflectedWeight N t c.b/6*gOrders (N-t) c.Z c.M c.Y) ≤
        Real.log N/4*((SignedReflection.Rj N 1 + SignedReflection.Rj N 2 : ℕ):ℝ) := by
    linarith only [hsum,hlegal]
  unfold observed F₃ G₃ average
  have hdiv := div_le_div_of_nonneg_right htotal c.positiveNorm.le
  calc
    _ = ((∑ t ∈ sample N, weight N t*(c.mode t).value c.h) -
      (1+2*c.θ)*(∑ t ∈ sample N, reflectedWeight N t c.b/4*fOrders (N-t) c.Z c.M c.Y) -
      6*c.θ*(∑ t ∈ sample N, reflectedWeight N t c.b/6*gOrders (N-t) c.Z c.M c.Y))/c.Bstar := by ring
    _ ≤ _ := hdiv.trans (by ring_nf; exact le_refl _)

theorem average_add (f g : ℕ → ℝ) :
    c.average (fun t => f t+g t) = c.average f + c.average g := by
  unfold average
  simp only [mul_add,sum_add_distrib,add_div]

theorem average_sub (f g : ℕ → ℝ) :
    c.average (fun t => f t-g t) = c.average f - c.average g := by
  unfold average
  simp only [mul_sub,sum_sub_distrib,sub_div]

theorem average_const_mul (k : ℝ) (f : ℕ → ℝ) :
    c.average (fun t => k*f t) = k*c.average f := by
  unfold average
  have h : (∑ t ∈ sample N, weight N t*(k*f t)) =
      k*(∑ t ∈ sample N, weight N t*f t) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    ring
  rw [h]
  ring
/-- The pointwise estimate (R5), summed with the nonnegative prime weights. -/
theorem lower_observed :
    c.average c.FF - c.average (fun t => c.J t*c.VV t) +
      kappa c.θ*c.average (fun t => c.Cmass t*c.FF t) -
      (503/500)*c.θ*c.average (fun t => c.Bmass t*c.VV t) -
      (503/500)*c.θ*eh c.h*c.average c.Bmass ≤ c.observed := by
  let lower (t : ℕ) := c.FF t - c.J t*c.VV t +
    kappa c.θ*(c.Cmass t*c.FF t) - ((503/500)*c.θ)*(c.Bmass t*c.VV t) -
    ((503/500)*c.θ*eh c.h)*c.Bmass t
  have hrow (t : ℕ) (ht : t ∈ sample N) : weight N t*lower t ≤ weight N t*(c.mode t).value c.h := by
    apply mul_le_mul_of_nonneg_left _ (weight_bounds ht).1
    dsimp [lower, FF,VV,J,Cmass,Bmass]
    have h := (c.mode t).lower_value c.theta_nonneg c.theta_max c.height_bound
    linarith only [h]
  have hsum : c.average lower ≤ c.observed :=
    div_le_div_of_nonneg_right (sum_le_sum (s:=sample N) hrow) c.positiveNorm.le
  dsimp [lower] at hsum
  rw [average_sub, average_sub, average_add, average_sub,
      average_const_mul, average_const_mul, average_const_mul] at hsum
  exact hsum
/-- A positive excess of the spectrum over its two reflected costs
implies an actual ordinary representation of N. -/
theorem positive_count (hmajor : ∀ t ∈ sample N, weight N t ≤ reflectedWeight N t c.b)
    (hpositive : 0 < c.observed-(1+2*c.θ)*c.F₃-6*c.θ*c.G₃) :
    0 < SignedReflection.Rj N 1 + SignedReflection.Rj N 2 := by
  by_contra! hn
  have hn' : SignedReflection.Rj N 1 + SignedReflection.Rj N 2 = 0 := by omega
  have h := c.comparison hmajor
  rw [hn', Nat.cast_zero, mul_zero, zero_div] at h
  linarith

end Cell
end Second.Rows


