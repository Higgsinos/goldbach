import SpectralChen.MellinFinite

/-! # Arithmetic formula for the double kernel -/
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix Filter MeasureTheory
open scoped Topology

variable {N : ℕ} {b c : Band} {f g u v : ℝ → ℂ}

theorem Realizes.I₂_eq (h : Realizes b f g) (j : Realizes c u v) (hn : 1 < N) :
    I₂ f g u v N = (N.totient:ℂ)/N * ∑ q ∈ c.mods N, ∑ l ∈ b.mods N,
      (if l.Coprime q then (1:ℂ)/l/q else 0) * ((b.cf N l:ℂ)*(c.cf N q:ℂ)) := by
  let P (x : Four) := raw₂ N (shift N x.1.1) (shift N x.1.2) (shift N x.2.1) (shift N x.2.2)
  let K (x : Four) := ∏' p, P x p
  let w (q l : ℕ) := if l.Coprime q then (1:ℂ)/l/q else 0
  have ha (x : Four) := local_limit hn (P x) (raw₂_bound hn x.1.1 x.1.2 x.2.1 x.2.2)
  have hm (p : Nat.Primes) : Continuous (fun x => P x p) := by
    unfold P raw₂ Bp B phase shift line
    split <;> fun_prop
  have ht := net_limit hn P K ha (fun p => (hm p).stronglyMeasurable)
    (fun x p => price_inc (raw₂_bound hn x.1.1 x.1.2 x.2.1 x.2.2 p))
    (twiceWeight f g u v) (h.weight_integrable.mul_prod j.weight_integrable)
    four (scale₂*scale₂) (fun _ => four_eq)
  have hex (S : Primes) (x : Four) : ∏ p ∈ S, P x p =
      ∑ q ∈ (modulus N S).divisors, ∑ l ∈ (modulus N S).divisors,
        w q l * (block N l x.1 * block N q x.2) := by
    let F (p : ℕ) := Bp p (shift N x.1.1) (shift N x.1.2)
    let G (p : ℕ) := Bp p (shift N x.2.1) (shift N x.2.2)
    change ∏ p ∈ S, (if p.val ∣ N then 1 else 1+(F p+G p)/p) = _
    rw [prime_reindex N S (fun p => 1+(F p+G p)/p)]
    simp_rw [add_div]
    rw [expand_two (modulus_sf N S) (fun p => F p/p) (fun p => G p/p)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.prod_div_distrib,product_cast (sf_dvd (modulus_sf N S) hq),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    unfold w
    split
    · rw [Finset.prod_div_distrib,product_cast (sf_dvd (modulus_sf N S) hl)]
      unfold F G block
      ring
    · simp
  have heq : four (fun x => twiceWeight f g u v x * K x) =
      ∑ q ∈ c.mods N, ∑ l ∈ b.mods N, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ)) := by
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ready b N,ready c N] with S hs hc
    simp_rw [hex]
    exact (h.eval_two j hn S hs hc w).symm
  change four (fun x => twiceWeight f g u v x * ((N.totient:ℂ)/N * K x)) = _
  simp_rw [mul_left_comm (twiceWeight f g u v _) ((N.totient:ℂ)/N)]
  rw [four_mul,heq]

end SpectralChen.Mellin
