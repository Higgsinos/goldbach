import SpectralChen.MellinExpansion

/-! # Extraction of the least-common-multiple coefficient by contour inversion -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave ArithmeticFunction
open scoped ArithmeticFunction.Moebius

structure Transform (F : Cut) (f : ℝ → ℂ) : Prop extends Decay f where
  invert : ∀ {x : ℝ}, 0 ≤ x → inverse f x = (F.phi x : ℂ)

theorem transformA : Transform Cut.pA hatA := ⟨hatA_decay,fun hx => hatA_inverse hx⟩
theorem transformB : Transform Cut.pB hatB := ⟨hatB_decay,fun hx => hatB_inverse hx⟩
theorem transformU : Transform Cut.pU hatU := ⟨hatU_decay,fun hx => hatU_inverse hx⟩
theorem transformV : Transform Cut.pV hatV := ⟨hatV_decay,fun hx => hatV_inverse hx⟩

lemma contour_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Integrable (f i)) :
    contour (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, contour (f i) := by
  simp only [contour,integral_finsetSum s h,Finset.sum_div]

lemma twice_sum {ι : Type*} (s : Finset ι) {f : ι → Plane → ℂ}
    (h : ∀ i ∈ s, Integrable (f i) planar) :
    twice (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, twice (f i) := by
  rw [twice_eq (integrable_finsetSum s h),integral_finsetSum s h,Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (twice_eq (h i hi)).symm

lemma four_sum {ι : Type*} (s : Finset ι) {f : ι → Four → ℂ}
    (h : ∀ i ∈ s, Integrable (f i) fourfold) :
    four (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, four (f i) := by
  rw [four_eq (integrable_finsetSum s h),integral_finsetSum s h,Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (four_eq (h i hi)).symm

def branch (N q : ℕ) (s : ℝ) := ∏ p ∈ q.primeFactors, (1-phase p (shift N s))
def block (N q : ℕ) (x : Plane) := ∏ p ∈ q.primeFactors, Bp p (shift N x.1) (shift N x.2)
def atom (f g : ℝ → ℂ) (N q : ℕ) (x : Plane) := weight f g x * block N q x

variable {q N : ℕ} {f g : ℝ → ℂ} {F G : Cut}

lemma prod_phase (N : ℕ) (hq : Squarefree q) (s : ℝ) :
    ∏ p ∈ q.primeFactors, (-phase p (shift N s)) =
      (μ q:ℂ) * Complex.exp (-(line s)*(len N q:ℂ)) := by
  rw [Finset.prod_neg,moebius_apply_of_squarefree hq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hq.ne_zero).mpr hq,
    cardDistinctFactors_eq_card_primeFactors]
  push_cast
  congr 1
  unfold phase
  rw [← Complex.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib,← Complex.ofReal_sum,
    ← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq,len,shift,Complex.ofReal_div]
  congr 1
  ring

lemma Transform.read (h : Transform F f) (N : ℕ) (hq : Squarefree q) :
    contour (fun s => f s * branch N q s) = (F.read N q : ℂ) := by
  have he (s : ℝ) : f s * branch N q s =
      ∑ d ∈ q.divisors, (μ d:ℂ) * (f s * Complex.exp (-(line s)*(len N d:ℂ))) := by
    simp only [branch,sub_eq_add_neg]
    rw [expand_one hq (fun p => -phase p (shift N s)),Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => by
      rw [prod_phase N (sf_dvd hq hd)]
      ring
  simp_rw [he]
  rw [contour_sum q.divisors (f := fun d s => (μ d:ℂ) *
      (f s * Complex.exp (-(line s)*(len N d:ℂ))))
    (fun d _ => (inverse_integrable h.integrable _).const_mul _),Cut.read,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [contour_mul,← inverse,h.invert (len_nonneg _ _),Cut.term,Complex.ofReal_mul]
  push_cast
  rfl

lemma B_norm {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖B x y‖ ≤ 3 := by
  have h : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (x*y) x])

lemma atom_integrable (hf : Decay f) (hg : Decay g) (hN : 1 < N) (q : ℕ) :
    Integrable (atom f g N q) planar := by
  have hc : Continuous (block N q) := by unfold block Bp B phase shift line; fun_prop
  have hm := (weight_measurable hf hg).mul hc.aestronglyMeasurable
  apply ((hf.integrable.mul_prod hg.integrable).norm.mul_const
    (3^(q.primeFactors.card):ℝ)).mono' hm
  filter_upwards with x
  change ‖weight f g x * block N q x‖ ≤ ‖weight f g x‖ * 3^q.primeFactors.card
  rw [norm_mul,block,norm_prod,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p _ => B_norm (phase_bound p (shift_pos hN x.1).le) (phase_bound p (shift_pos hN x.2).le)))
    (norm_nonneg _)

lemma atom_sum (hf : Transform F f) (hg : Transform G g) (hN : 1 < N) (hq : Squarefree q) :
    ∑ d ∈ q.divisors, twice (atom f g N d) =
      ∑ d ∈ q.divisors, (F.coeff G N d:ℂ) := by
  rw [← twice_sum q.divisors (fun d _ => atom_integrable hf.toDecay hg.toDecay hN d),
    ← Complex.ofReal_sum,← Cut.read_mul,Complex.ofReal_mul,← hf.read N hq,← hg.read N hq]
  have he (x : Plane) : ∑ d ∈ q.divisors, atom f g N d x =
      (f x.1 * branch N q x.1)*(g x.2 * branch N q x.2) := by
    unfold atom weight block branch
    rw [← Finset.mul_sum,← expand_one hq (fun p => Bp p (shift N x.1) (shift N x.2)),
      mul_mul_mul_comm (f x.1) _ (g x.2),← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by unfold Bp B; ring
  simp_rw [he,twice,contour_mul]
  rw [mul_comm,← contour_mul]
  apply congrArg contour
  funext s
  exact mul_comm _ _

theorem coefficient (hf : Transform F f) (hg : Transform G g) (hN : 1 < N)
    (hq : Squarefree q) : twice (atom f g N q) = (F.coeff G N q:ℂ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have he := atom_sum hf hg hN hq
    have hm : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne_zero⟩
    rw [← Finset.add_sum_erase _ _ hm,← Finset.add_sum_erase _ (fun d => (F.coeff G N d:ℂ)) hm] at he
    have hs : ∑ d ∈ q.divisors.erase q, twice (atom f g N d) =
        ∑ d ∈ q.divisors.erase q, (F.coeff G N d:ℂ) := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hn,ht⟩ := Finset.mem_erase.mp hd
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero)
        (Nat.dvd_of_mem_divisors ht)) hn) (sf_dvd hq ht)
    rw [hs] at he
    exact add_right_cancel he

end SpectralChen.Mellin
