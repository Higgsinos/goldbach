import SpectralChen.BoxData

/-!
# Separation with square-summable weights

The long Möbius convolution has a logarithmic second moment but need
not have a logarithmic maximum. We run the bisection with coefficient
energy as the additive quantity on both axes.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve
open scoped Classical

def charge (s : Finset ℕ) (a : ℕ → ℂ) := ∑ i ∈ s, ‖a i‖^2

theorem charge_nonneg (s : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ charge s a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem charge_mono {s t : Finset ℕ} (h : s ⊆ t) (a : ℕ → ℂ) : charge s a ≤ charge t a :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem split_charge (s : Finset ℕ) (a : ℕ → ℂ) (y : ℕ → ℕ) (p : ℕ) :
    charge (before s y p) a + charge (after s y p) a = charge s a :=
  sum_filter_add_sum_filter_not s (fun d => y d < p) _

theorem prefix_energy (T : Finset ℕ+) (l : ℕ) (S U : Finset ℕ) (a b : ℕ → ℂ)
    (y : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ s ⊆ S, ∀ t ⊆ U, blockCost T l (rectangular s t a b) ≤
      C * (√(charge s a)*√(charge t b))) (k : ℕ)
    {s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ U)
    {x : ℕ} (hx : ∀ i ∈ t, x ≤ i ∧ i < x+2^k) :
    blockCost T l (prefixSum s t a b y) ≤ ((k:ℝ)+1)*C*(√(charge s a)*√(charge t b)) := by
  induction k generalizing s t x with
  | zero =>
    rw [prefix_single s t a b y (x:=x) (by intro i hi; have h := hx i hi; simp at h; omega)]
    refine (hr _ ((filter_subset _ _).trans hs) _ ht).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (charge_mono (filter_subset _ _) a)) (by positivity)) hC
  | succ k ih =>
    let p := x+2^k
    let s₁ := before s y p
    let s₂ := after s y p
    let t₁ := before t id p
    let t₂ := after t id p
    have hs₁ : s₁ ⊆ s := filter_subset _ _
    have hs₂ : s₂ ⊆ s := filter_subset _ _
    have ht₁ : t₁ ⊆ t := filter_subset _ _
    have ht₂ : t₂ ⊆ t := filter_subset _ _
    have h₁ := ih (hs₁.trans hs) (ht₁.trans ht) (x:=x) (fun i hi =>
      ⟨(hx i (ht₁ hi)).1,(mem_filter.mp hi).2⟩)
    have h₂ := ih (hs₂.trans hs) (ht₂.trans ht) (x:=p) (by
      intro i hi
      have h := (hx i (ht₂ hi)).2
      rw [pow_succ] at h
      have hh : ¬i < p := (mem_filter.mp hi).2
      unfold p at *
      omega)
    have h₃ := hr s₂ (hs₂.trans hs) t₁ (ht₁.trans ht)
    have hc : √(charge s₁ a)*√(charge t₁ b) + √(charge s₂ a)*√(charge t₂ b) ≤
        √(charge s a)*√(charge t b) := by
      rw [← split_charge s a y p, ← split_charge t b id p]
      exact sqrt_pair (charge_nonneg _ _) (charge_nonneg _ _) (charge_nonneg _ _) (charge_nonneg _ _)
    have hd : √(charge s₂ a)*√(charge t₁ b) ≤ √(charge s a)*√(charge t b) := by
      exact mul_le_mul (sqrt_le_sqrt (charge_mono hs₂ a))
        (sqrt_le_sqrt (charge_mono ht₁ b)) (by positivity) (by positivity)
    rw [prefix_split s t a b y p]
    refine (blockCost_add _ _ _ _).trans (add_le_add
      ((blockCost_add _ _ _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
    rw [← mul_add, Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hd hC)).trans_eq (by ring)


theorem sieve_charge (M R : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :
    √(((2*(R:ℝ))^2 + 4*π*M) * ∑ i ∈ s, ‖a i‖^2) ≤
      4*(√(M:ℝ)+R)*√(charge s a) := by
  rw [sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_sqrt (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg M),
    mul_nonneg (sqrt_nonneg (M:ℝ)) (Nat.cast_nonneg R)]

theorem rectangle_energy {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) :
    blockCost T l (rectangular s t a b) ≤
      sieveConstant M K R l 1 * (√(charge s a)*√(charge t b)) := by
  refine (bilinear hR hl hT s t a b hM hK hs ht).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (sieve_charge M R s a) (sieve_charge K R t b)
      (by positivity) (by positivity)) (by positivity :
        0 ≤ (R:ℝ)*l.totient)).trans_eq ?_
  unfold sieveConstant
  ring

theorem product_energy {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : charge s a ≤ M*Z^2) (hb : charge (Icc 1 K) b ≤ K*Z^2)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    blockCost T l (productWindow s a b x y) ≤
    2*((Nat.log 2 K:ℕ)+2:ℝ)*sieveConstant M K R l 1 * ((√(M:ℝ)*Z)*(√(K:ℝ)*Z)) := by
  let C := sieveConstant M K R l 1
  have hC : 0 ≤ C := by unfold C sieveConstant; positivity
  have h (z : ℕ → ℕ) : blockCost T l (prefixSum s (Icc 1 K) a b z) ≤
      (((Nat.log 2 K:ℕ):ℝ)+2)*C*((√(M:ℝ)*Z)*(√(K:ℝ)*Z)) := by
    have hx : ∀ i ∈ Icc 1 K, 1 ≤ i ∧ i < 1+2^(Nat.log 2 K+1) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      omega
    refine (prefix_energy T l s (Icc 1 K) a b z hC ?_ (Nat.log 2 K+1)
      (Subset.refl _) (Subset.refl _) hx).trans ?_
    · exact fun t ht u hu => rectangle_energy hR hl hT t u a b hM hK
        (fun i hi => (mem_Icc.mp (hs (ht hi))).2) (fun i hi => (mem_Icc.mp (hu hi)).2)
    · rw [Nat.cast_add,Nat.cast_one,show ∀ i : ℝ, i+1+1=i+2 by intro; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha' := sqrt_le_sqrt ha
      have hb' := sqrt_le_sqrt hb
      rw [sqrt_mul (by positivity),sqrt_sq hz.le] at ha' hb'
      exact mul_le_mul ha' hb' (by positivity) (by positivity)
  rw [productWindow_eq s a b x y hxy]
  exact (blockCost_sub _ _ _ _).trans ((add_le_add (h y) (h x)).trans_eq (by unfold C; ring))

theorem energy_power {T : Finset ℕ+} {R l : ℕ} (hr : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : charge s a ≤ M*Z^2) (hb : charge (Icc 1 K) b ≤ K*Z^2)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K)
    {N : ℝ} (hn : 0 ≤ N) (hp : (M:ℝ)*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    (hlog : ((Nat.log 2 K:ℕ):ℝ)+2 ≤ Z) :
    blockCost T l (productWindow s a b x y) ≤
      (1/(l.totient:ℝ)) * (320*Z^3*N/Z^40) := by
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := saving_numeric (by positivity : 0 ≤ (M:ℝ)) (by positivity : 0 ≤ (K:ℝ))
    hn hr' hp hM hK hR hL
  refine (product_energy hr hl hT s a b hm hk hs hz ha hb x y hxy).trans ?_
  unfold sieveConstant
  calc
    _ = 32*Z^2*(((Nat.log 2 K:ℕ):ℝ)+2) *
        (Z^40*(√(M:ℝ)+R)*(√(K:ℝ)+R)*(√(M:ℝ)*√(K:ℝ))) /
        (Z^40*R*l.totient) := by field_simp; ring
    _ ≤ 32*Z^2*Z*(10*N*R)/(Z^40*R*l.totient) := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog (by positivity)) h (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end SpectralChen.Boxes