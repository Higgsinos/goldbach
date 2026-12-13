import SpectralChen.MellinLimit

/-! # The one-coordinate kernel with denominator p and no singular series -/
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def R₀ (t : ℝ) (x y : ℂ) := (1+(t:ℂ)*B x y)/Zp t x y

lemma Local.R₀_delta {t : ℝ} {x y : ℂ} (h : Local t x y) :
    ‖R₀ t x y - 1‖ ≤ 4*t^2*‖S x y‖ := by
  have hid : R₀ t x y-1 = -(t:ℂ)^2*S x y*(x*y)/D t x y := by
    rw [R₀,Zp,div_div_eq_mul_div,div_sub_one h.D_ne]
    unfold D S B
    ring
  rw [hid,norm_div,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg h.nonneg]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
  calc
    _ ≤ t^2*‖S x y‖ := mul_le_of_le_one_right (by positivity) hxy
    _ = 4*t^2*‖S x y‖*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.D_lower (by positivity)

def meanTerm (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else R₀ (1/p.val) (phase p u) (phase p v)
def meanTail (N : ℕ) (u v : ℂ) := ∏' p, meanTerm N u v p
def meanResidue (N : ℕ) (u v : ℂ) := (Kernel.single u v).part N * meanTail N u v
def raw₀ (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + Bp p u v / p
def K₀ (N : ℕ) (u v : ℂ) := (N.totient:ℂ) / N * ∏' p, raw₀ N u v p

variable {N : ℕ} {u v : ℂ}

lemma mean_bound (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (p : Nat.Primes) :
    ‖meanTerm N u v p-1‖ ≤ Kernel.major p := by
  have h := phase_local p.prop.two_le hu hv
  unfold meanTerm Kernel.major
  split
  · simp only [sub_self,norm_zero]; positivity
  apply h.R₀_delta.trans
  apply le_trans (mul_le_mul_of_nonneg_left h.S_bound (by positivity))
  rw [div_pow,one_pow]
  linarith only [show 0 ≤ 1/(p:ℝ)^2 by positivity]

lemma mean_multipliable (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    Multipliable (meanTerm N u v) := by
  have hs := Kernel.major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mean_bound N hu hv)
  simpa using multipliable_one_add_of_summable hs

theorem mean_vertical : ∀ᶠ N : ℕ in atTop, ∀ u v : ℂ, 0 ≤ u.re → 0 ≤ v.re →
    ‖meanResidue N u v‖ ≤ Kernel.lineBound N * Kernel.tailConstant := by
  filter_upwards [Kernel.part_vertical] with N hN
  intro u v hu hv
  rw [meanResidue,norm_mul]
  have h := hN (.single u v) ⟨hu,hv⟩
  apply mul_le_mul h _ (norm_nonneg _) ((norm_nonneg _).trans h)
  apply le_of_tendsto (Tendsto.norm (mean_multipliable N hu hv).hasProd)
  filter_upwards with s
  apply (Kernel.prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => mean_bound N hu hv p).trans
    (Kernel.major_summable.sum_le_tsum s (by intros; unfold Kernel.major; positivity)))

theorem mean_product (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p => raw₀ N u v p * tot N p) (meanResidue N u v * Z u v) := by
  have ha := primes_of_modulus hN (fun p => A (1/p) (phase p u) (phase p v))
  have hb := (mean_multipliable N hu.le hv.le).hasProd
  apply ((ha.mul hb).mul (Z_product hu hv)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · simp only [raw₀,tot,meanTerm,hp,ite_true,one_mul,mul_one,h.A_cancel]
    simp
  · simp only [raw₀,tot,meanTerm,hp,ite_false,one_mul,mul_one,R₀,div_mul_cancel₀ _ h.Zp_ne,Bp]
    simp [div_eq_mul_inv,mul_comm]

theorem K₀_eq (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    K₀ N u v = meanResidue N u v * Z u v := by
  have h : (N.totient:ℂ)/N ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)).ne')
    (by exact_mod_cast hN)
  have hc := (mean_product hN hu hv).div₀ (tot_product hN) h
  have heq := hc.congr_fun (g := raw₀ N u v)
    (fun p => (mul_div_cancel_right₀ _ (tot_ne N p)).symm)
  rw [K₀,heq.tprod_eq,mul_div_cancel₀ _ h]

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

theorem mean_limit {a b : ι → ℂ} (h : Tendsto n l atTop)
    (ha : ∀ᶠ i in l, Central (Real.log (n i)) (a i))
    (hb : ∀ᶠ i in l, Central (Real.log (n i)) (b i)) :
    Tendsto (fun i => meanResidue (n i) (a i) (b i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  have hc (p : Nat.Primes) : Tendsto (fun i => meanTerm (n i) (a i) (b i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => 4*(1/(p:ℝ))^2*16*Real.log p^2/Real.log (n i))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [ha,hb,hl.eventually (eventually_gt_atTop 0)] with i hi hj ht
      change 0 < Real.log (n i) at ht
      unfold meanTerm
      split
      · rw [sub_self,norm_zero]; positivity
      apply (phase_local p.prop.two_le hi.1 hj.1).R₀_delta.trans
      apply le_trans (mul_le_mul_of_nonneg_left (center_S p ht hi hj) (by positivity))
      exact le_of_eq (by ring)
    · exact tendsto_const_nhds.div_atTop hl
  have hd := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => meanTerm (n i) (a i) (b i) p - 1) (g := fun _ => 0)
    Kernel.major_summable hc ((ha.and hb).mono fun i hi => mean_bound (n i) hi.1.1 hi.2.1)
  have he := Kernel.part_limit (K := fun i => .single (a i) (b i)) h (ha.and hb)
  simpa [meanResidue,meanTail] using he.mul hd

theorem K₀_limit (h : Tendsto n l atTop) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ)*K₀ (n i) (shift (n i) s) (shift (n i) t))
      l (𝓝 (form s t)) := by
  have ht := (mean_limit h (shift_small h s) (shift_small h t)).mul (shift_Z h s t)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 1)] with i hn
  rw [K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t)]
  ring

end SpectralChen.Mellin
