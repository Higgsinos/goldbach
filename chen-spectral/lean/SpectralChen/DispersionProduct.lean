import SpectralChen.DispersionPrefix

/-!
# A large sieve bound for a product interval
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

def sieveConstant (M K R l : ℕ) (A : ℝ) :=
  16*A*(√(M:ℝ)+R)*(√(K:ℝ)+R) / ((R:ℝ)*l.totient)

theorem sieve_root (M R : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    √(((2*(R:ℝ))^2 + 4*π*M) * ∑ i ∈ s, ‖a i‖^2) ≤
      4*(√(M:ℝ)+R)*A*√(s.card:ℝ) := by
  have h₁ : √((2*(R:ℝ))^2 + 4*π*M) ≤ 4*(√(M:ℝ)+R) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg M),
      mul_nonneg (sqrt_nonneg (M:ℝ)) (Nat.cast_nonneg R)]
  have h₂ : √(∑ i ∈ s, ‖a i‖^2) ≤ A*√(s.card:ℝ) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity), mul_comm]
    exact (sum_le_sum (fun i (hi : i ∈ s) =>
      pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2)).trans_eq (by simp)
  rw [sqrt_mul (by positivity), mul_assoc _ A]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem rectangle_sieve {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    blockCost T l (rectangular s t a b) ≤
      sieveConstant M K R l A * (√(s.card:ℝ)*√(t.card:ℝ)) := by
  refine (bilinear hR hl hT s t a b hM hK hs ht).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (sieve_root M R hA s a ha) (sieve_root K R one_pos.le t b hb)
      (by positivity) (by positivity)) (by positivity :
        0 ≤ (R:ℝ)*l.totient)).trans_eq ?_
  unfold sieveConstant
  ring

def productWindow (s : Finset ℕ) (a b : ℕ → ℂ) (x y : ℕ → ℕ) : Spectrum :=
  fun _ χ => ∑ d ∈ s, a d * χ d * twisted (Ioc (x d) (y d)) b χ

theorem productWindow_eq (s : Finset ℕ) (a b : ℕ → ℂ) (x y : ℕ → ℕ)
    {K : ℕ} (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    productWindow s a b x y =
      prefixSum s (Icc 1 K) a b y - prefixSum s (Icc 1 K) a b x := by
  funext r χ
  simp only [Pi.sub_apply, productWindow, prefixSum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h := hxy d hd
  rw [← mul_sub]
  congr 1
  have he (u : ℕ) (hu : u ≤ K) : (Icc 1 K).filter (fun j => j ≤ u) = Ioc 0 u := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  unfold twisted
  rw [he (y d) h.2, he (x d) (h.1.trans h.2)]
  exact eq_sub_of_add_eq (by rw [add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) h.1])

theorem product_sieve {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : s ⊆ Icc 1 M) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ j, ‖b j‖ ≤ 1)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    blockCost T l (productWindow s a b x y) ≤
    2*((Nat.log 2 K:ℕ)+2:ℝ)*sieveConstant M K R l A * (√(M:ℝ)*√(K:ℝ)) := by
  let C := sieveConstant M K R l A
  have hC : 0 ≤ C := by unfold C sieveConstant; positivity
  have h (z : ℕ → ℕ) : blockCost T l (prefixSum s (Icc 1 K) a b z) ≤
      (((Nat.log 2 K:ℕ):ℝ)+2)*C*(√(M:ℝ)*√(K:ℝ)) := by
    have hx : ∀ i ∈ Icc 1 K, 1 ≤ i ∧ i < 1+2^(Nat.log 2 K+1) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      omega
    refine (prefix_bound T l s (Icc 1 K) a b z hC ?_ (Nat.log 2 K+1)
      (Subset.refl _) (Subset.refl _) hx).trans ?_
    · exact fun t ht u hu => rectangle_sieve hR hl hT t u a b hM hK
        (fun i hi => (mem_Icc.mp (hs (ht hi))).2) (fun i hi => (mem_Icc.mp (hu hi)).2)
        hA (fun i hi => ha i (ht hi)) (fun j _ => hb j)
    · have hcard : s.card ≤ M := (card_le_card hs).trans_eq (by simp)
      simp only [Nat.cast_add, Nat.cast_one, show ∀ i : ℝ, i+1+1=i+2 by intro; ring,
        Nat.card_Icc, Nat.add_sub_cancel]
      gcongr
  rw [productWindow_eq s a b x y hxy]
  exact (blockCost_sub _ _ _ _).trans ((add_le_add (h y) (h x)).trans_eq (by unfold C; ring))

end SpectralChen.LargeSieve