import Second.Flow.Symbols

namespace Second.Flow

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compactC (r : ι → ℝ) (b : Bool) : Finset ι → ℝ := analyticC r (analyticSymbol b 16384)

def infiniteC (r : ι → ℝ) (b : Bool) (L : ℝ) : Finset ι → ℝ := analyticC r (analyticSymbol b (L^2))

lemma compact_symbol_bounds (r : ι → ℝ) (hr : ∀ p, 0 < r p) (b : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ Real.exp 460) :
    (∀ R : Finset ι, |compactC r b R-1| ≤ 16/10000000) ∧
    (∀ R : Finset ι, |compactC r b R| ≤ 1000002/1000000) ∧
    (∀ (R : Finset ι) (a : ι → ℝ), InAmplitude (fun _ => 1) a → ∀ s,
      -(16/1000000000000:ℝ) ≤ observable r (compactC r b) R a s) ∧
    1-(16/1000000000000:ℝ) ≤ compactC r b ∅ ∧ compactC r b ∅ ≤ 1 := by
  have hH : ∀ R : Finset ι, harmonicSum R.card ≤ 461 := by
    intro R
    have hdim := (by exact_mod_cast Finset.card_le_univ R : (R.card:ℝ) ≤ Fintype.card ι).trans hcard
    linarith [harmonicSum_bound (Z := 460) (by norm_num) hdim]
  have h := symbol_tensor_bounds r hr b 16384 461 (1/1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hv hH
  have hcoef : ∀ R : Finset ι, |compactC r b R-1| ≤ 16/10000000 := by
    intro R
    exact (h.1 R).trans (by norm_num)
  refine ⟨hcoef,?_,?_,?_,h.2.2.2⟩
  · intro R
    have habs : |compactC r b R| ≤ |compactC r b R-1|+1 := by
      simpa using abs_add_le (compactC r b R-1) 1
    linarith [hcoef R]
  · intro R a ha s
    exact (show -(16/1000000000000:ℝ) ≤ -1/(15*16384^3*(1/1000)) by norm_num).trans (h.2.1 R a ha s)
  · exact (show 1-(16/1000000000000:ℝ) ≤ 1-1/(15*16384^3*(1/1000)) by norm_num).trans h.2.2.1

/-- The compact negative price is independent of the frequency window. -/
lemma compact_negative_cap (r : ι → ℝ) (hr : ∀ p, 0 < r p) (b : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ Real.exp 460)
    (H η c x β : ℝ) (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) :
    SupportBound r H η c 10000000 x β (-1) (compactC r b) a (10005/10000) := by
  have h := compact_symbol_bounds r hr b hv hcard
  intro S hS R lam hlam
  have hlo : ∀ s, -(16/1000000000000:ℝ) ≤ observable r (compactC r b) R lam s :=
    h.2.2.1 R lam (fun p => ⟨(hlam p).1,(hlam p).2.trans (ha p)⟩)
  have htr : trace r (observable r (compactC r b) R lam) ≤ 1000002/1000000 := by
    rw [trace_observable r hr]
    exact (le_abs_self _).trans (h.2.1 R)
  have hneg := negative_cap r hr S (observable r (compactC r b) R lam) hS.1
    (by norm_num) hlo htr
  linarith

/-- The short compact source uses the exact spectral cost average. -/
lemma compact_short_price (r : ι → ℝ) (hr : ∀ p, 0 < r p) (b : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ Real.exp 460)
    (H η c x β : ℝ) (I : Finset ι) (hβ : 0 < β) (hgate : cost r I ≤ x)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    SupportBound r H η c 10000000 x β σ (compactC r b) (maskAmplitude I)
      (β*(1000002/1000000)*6*Real.exp (-x)*(2:ℝ)^I.card*(c+η*(H/2-x+cost r I/2))) :=
  short_source _ _ _ _ _ _ _ _ _ _ hr hβ hσ (by norm_num)
    (compact_symbol_bounds r hr b hv hcard).2.1 hgate

lemma infinite_scale_constants {L v : ℝ} (hL : 4600 ≤ L) (hv : 0 < v)
    (hv' : (738/1000:ℝ)/((89/1000)*L) ≤ v) :
    64 ≤ L^2 ∧ 0 ≤ 1+(89/1000:ℝ)*L ∧ (1+(89/1000:ℝ)*L)/L^2 ≤ 1/50000 ∧
    ((1+(89/1000:ℝ)*L)/L^2)^3/15 ≤ 1/100000000000 ∧
    L^2*(1/(15*(L^2)^3*v)) ≤ 1/100000000000 ∧
    1/(15*(L^2)^3*v) ≤ 1/1000000000000 := by
  have hLp : 0 < L := by linarith
  have hL2 : 64 ≤ L^2 := by nlinarith [sq_nonneg (L-4600)]
  have hL3 : (4600:ℝ)^3 ≤ L^3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hpos : 0 ≤ 1+(89/1000:ℝ)*L := by positivity
  have hα : (1+(89/1000:ℝ)*L)/L^2 ≤ 1/50000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L-4600)]
  have hα3 : ((1+(89/1000:ℝ)*L)/L^2)^3/15 ≤ 1/100000000000 := by
    have hp := pow_le_pow_left₀ (div_nonneg hpos (by positivity)) hα 3
    norm_num at hp ⊢
    linarith
  have hvL : 738/1000 ≤ v*((89/1000:ℝ)*L) := (div_le_iff₀ (by positivity)).mp hv'
  have hvL3 : (738/1000:ℝ)*L^3 ≤ (89/1000:ℝ)*L^4*v := by
    have h := mul_le_mul_of_nonneg_right hvL (pow_nonneg hLp.le 3)
    linear_combination h
  have hv4 : (738/1000:ℝ)*(4600:ℝ)^3 ≤ (89/1000:ℝ)*L^4*v :=
    (mul_le_mul_of_nonneg_left hL3 (by norm_num)).trans hvL3
  have hcost : L^2*(1/(15*(L^2)^3*v)) ≤ 1/100000000000 := by
    rw [show L^2*(1/(15*(L^2)^3*v)) = 1/(15*L^4*v) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have htrace : 1/(15*(L^2)^3*v) ≤ 1/1000000000000 := by
    have hmul := mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ L^2 by linarith) (show 0 ≤ 1/(15*(L^2)^3*v) by positivity)
    linarith only [hmul.trans hcost]
  exact ⟨hL2,hpos,hα,hα3,hcost,htrace⟩

lemma infinite_symbol_bounds (r : ι → ℝ) (hr : ∀ p, 0 < r p) (b : Bool)
    (L v : ℝ) (hL : 4600 ≤ L) (hv : 0 < v) (hv' : (738/1000:ℝ)/((89/1000)*L) ≤ v)
    (hv'' : v ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ Real.exp ((89/1000)*L)) :
    (∀ R : Finset ι, |infiniteC r b L R| ≤ 1000002/1000000) ∧
    (∀ (R : Finset ι) (a : ι → ℝ), InAmplitude (fun _ => 1) a → ∀ s,
      -1/(15*(L^2)^3*v) ≤ observable r (infiniteC r b L) R a s) ∧
    1-1/(15*(L^2)^3*v) ≤ infiniteC r b L ∅ ∧ infiniteC r b L ∅ ≤ 1 := by
  obtain ⟨hh,hK,hα,hα3,hcost,htrace⟩ := infinite_scale_constants hL hv hv'
  have hH : ∀ R : Finset ι, harmonicSum R.card ≤ 1+(89/1000:ℝ)*L := by
    intro R
    apply harmonicSum_bound (Z := (89/1000:ℝ)*L) (by positivity)
    exact (by exact_mod_cast Finset.card_le_univ R : (R.card:ℝ) ≤ Fintype.card ι).trans hcard
  have h := symbol_tensor_bounds r hr b (L^2) (1+(89/1000:ℝ)*L) v hh hK (hα.trans (by norm_num)) hv hv'' hH
  refine ⟨?_,h.2.1,h.2.2⟩
  intro R
  have habs : |infiniteC r b L R| ≤ |infiniteC r b L R-1|+1 := by simpa using abs_add_le (infiniteC r b L R-1) 1
  have hc := h.1 R
  change |infiniteC r b L R-1| ≤ _ at hc
  exact habs.trans (by linarith [hc,hα3,htrace])

lemma infinite_negative_cap (r : ι → ℝ) (hr : ∀ p, 0 < r p) (b : Bool)
    (L v k x β : ℝ) (hL : 4600 ≤ L) (hv : 0 < v) (hv' : (738/1000:ℝ)/((89/1000)*L) ≤ v)
    (hv'' : v ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ Real.exp ((89/1000)*L))
    (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) : InfiniteSupport r L k (L^2) x β (-1) (infiniteC r b L) a (1002/1000) := by
  have h := infinite_symbol_bounds r hr b L v hL hv hv' hv'' hcard
  obtain ⟨_,_,_,_,hcost,_⟩ := infinite_scale_constants hL hv hv'
  intro S hS R lam hlam
  have hlo := h.2.1 R lam (fun p => ⟨(hlam p).1,(hlam p).2.trans (ha p)⟩)
  have htr : trace r (observable r (infiniteC r b L) R lam) ≤ 1000002/1000000 := by
    rw [trace_observable r hr]
    exact (le_abs_self _).trans (h.1 R)
  have hneg := negative_cap r hr S (observable r (infiniteC r b L) R lam) hS.1
    (by positivity : 0 ≤ 1/(15*(L^2)^3*v)) (by simpa only [neg_div] using hlo) htr
  linarith only [hneg,hcost]

end
end Second.Flow
