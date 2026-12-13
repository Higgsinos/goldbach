import SpectralChen.MellinFinite

/-! # Passage from finite divisor sums to the one-pair kernels -/
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix Filter MeasureTheory
open scoped Topology

variable {N r : ℕ} {b : Band} {f g : ℝ → ℂ}

theorem Realizes.transfer (h : Realizes b f g) (hn : 1 < N)
    (P : Plane → Nat.Primes → ℂ) (K : Plane → ℂ) (w : ℕ → ℂ)
    (hp : ∀ x, HasProd (P x) (K x))
    (hm : ∀ p, Continuous (fun x => P x p)) (hb : ∀ x p, ‖P x p‖ ≤ 1 + price N p)
    (hex : ∀ᶠ S : Primes in atTop, ∀ x, ∏ p ∈ S, P x p =
      ∑ d ∈ (modulus N S).divisors, w d * block N d x) :
    twice (fun x => weight f g x * K x) = ∑ d ∈ b.mods N, w d * (b.cf N d:ℂ) := by
  have ht := net_limit hn P K hp (fun p => (hm p).stronglyMeasurable) hb (weight f g)
    h.weight_integrable twice scale₂ (fun _ => twice_eq)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hex,ready b N] with S hS hr
  simp_rw [hS]
  exact (h.eval_one hn S hr w).symm

theorem Realizes.I₁_eq (h : Realizes b f g) (hn : 1 < N) :
    I₁ f g N = ((∑ q ∈ b.mods N, b.cf N q / (q.totient:ℝ):ℝ):ℂ) := by
  let P (x : Plane) := raw₁ N (shift N x.1) (shift N x.2)
  have ha (x : Plane) := local_limit hn (P x) (raw₁_bound hn x.1 x.2)
  refine Eq.trans (h.transfer hn P (fun x => ∏' p, P x p) (fun q => (q.totient:ℂ)⁻¹)
    ha ?_ (fun x p => price_inc (raw₁_bound hn x.1 x.2 p)) ?_) ?_
  · intro p
    unfold P raw₁ Bp B phase shift line
    split <;> fun_prop
  · filter_upwards with S
    intro x
    let F (p : ℕ) := Bp p (shift N x.1) (shift N x.2) / ((p:ℂ)-1)
    change ∏ p ∈ S, (if p.val ∣ N then 1 else 1+F p) = _
    rw [prime_reindex N S (fun p => 1+F p),expand_one (modulus_sf N S)]
    apply Finset.sum_congr rfl
    intro q hq
    unfold F
    rw [Finset.prod_div_distrib,totient_cast (sf_dvd (modulus_sf N S) hq),div_eq_mul_inv,mul_comm]
    rfl
  · push_cast
    exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv,mul_comm]

theorem Realizes.IStar_eq (h : Realizes b f g) (hn : 1 < N) (he : 2 ∣ N)
    (hr : Squarefree r) (hc : r.Coprime N) :
    IStar f g N r = ((∑ q ∈ b.mods N, if r ∣ q then b.cf N q / (q.totient:ℝ) else 0:ℝ):ℂ) := by
  let P (x : Plane) := rawStar N r (shift N x.1) (shift N x.2)
  have ha (x : Plane) : HasProd (P x) (∏' p, P x p) :=
    (forced_product (by omega) he hr.ne_zero hc (shift_pos hn x.1)
      (shift_pos hn x.2)).multipliable.hasProd
  refine Eq.trans (h.transfer hn P (fun x => ∏' p, P x p)
    (fun q => if r ∣ q then (q.totient:ℂ)⁻¹ else 0) ha ?_ ?_ ?_) ?_
  · intro p
    by_cases hp : p.val ∣ r <;> by_cases hq : p.val ∣ N <;>
      simp only [P,rawStar,raw₁,hp,hq,ite_true,ite_false,Bp,B,phase,shift,line] <;> fun_prop
  · intro x p
    unfold P rawStar
    split
    · exact (price_phi hn x.1 x.2 p).trans (le_add_of_nonneg_left zero_le_one)
    · exact price_inc (raw₁_bound hn x.1 x.2 p)
  · filter_upwards [modulus_member hr hc] with S hS
    intro x
    unfold P
    rw [prime_star_reindex hc,expand_forced (modulus_sf N S) (Nat.dvd_of_mem_divisors hS)
      (fun p => Bp p (shift N x.1) (shift N x.2)/((p:ℂ)-1))]
    apply Finset.sum_congr rfl
    intro q hq
    split
    · rw [Finset.prod_div_distrib,totient_cast (sf_dvd (modulus_sf N S) hq),div_eq_mul_inv,mul_comm]
      rfl
    · rw [zero_mul]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp [div_eq_mul_inv,mul_comm]

theorem Realizes.I₀_eq (h : Realizes b f g) (hn : 1 < N) :
    I₀ f g N = (N.totient:ℂ)/N * ((∑ q ∈ b.mods N, b.cf N q / (q:ℝ):ℝ):ℂ) := by
  let P (x : Plane) := raw₀ N (shift N x.1) (shift N x.2)
  have ha (x : Plane) := local_limit hn (P x) (raw₀_bound hn x.1 x.2)
  have ht := h.transfer hn P (fun x => ∏' p, P x p) (fun q => (q:ℂ)⁻¹) ha
    (by intro p; unfold P raw₀ Bp B phase shift line; split <;> fun_prop)
    (fun x p => price_inc (raw₀_bound hn x.1 x.2 p)) (by
      filter_upwards with S
      intro x
      let F (p : ℕ) := Bp p (shift N x.1) (shift N x.2) / p
      change ∏ p ∈ S, (if p.val ∣ N then 1 else 1+F p) = _
      rw [prime_reindex N S (fun p => 1+F p),expand_one (modulus_sf N S)]
      apply Finset.sum_congr rfl
      intro q hq
      unfold F
      rw [Finset.prod_div_distrib,product_cast (sf_dvd (modulus_sf N S) hq),div_eq_mul_inv,mul_comm]
      rfl)
  change twice (fun x => weight f g x * ((N.totient:ℂ)/N * ∏' p, P x p)) = _
  simp_rw [mul_left_comm (weight f g _) ((N.totient:ℂ)/N)]
  rw [twice_mul,ht]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv,mul_comm]

end SpectralChen.Mellin
