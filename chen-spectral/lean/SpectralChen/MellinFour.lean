import SpectralChen.MellinConvergence

/-! # The four-frequency limit for the two-coordinate mean -/
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

def twiceWeight (f g u v : ℝ → ℂ) (p : Four) :=
  weight f g p.1 * weight u v p.2

lemma M₂_weight {f g u v : ℝ → ℂ} (hf : Decay f) (hg : Decay g) (hu : Decay u) (hv : Decay v) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, 2 ∣ N → ∀ p : Four,
      ‖twiceWeight f g u v p * M₂ N p‖ ≤ C * (envelope p.1 * envelope p.2) := by
  obtain ⟨A,ha,ha'⟩ := weighted_zeta hf hg
  obtain ⟨B,hb,hb'⟩ := weighted_zeta hu hv
  refine ⟨residueCost*(A*B),?_⟩
  filter_upwards [ha',hb',double_growth,eventually_gt_atTop 1] with N haN hbN hr hn
  rintro he ⟨⟨s,t⟩,a,b⟩
  let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
  have heq : twiceWeight f g u v ((s,t),(a,b)) * M₂ N ((s,t),(a,b)) =
      k.residue N * ((f s*g t*LZ N s t)*(u a*v b*LZ N a b)) := by
    change f s*g t*(u a*v b) * ((Real.log N:ℂ)^2 *
      K₂ N (shift N s) (shift N t) (shift N a) (shift N b)/singularSeries N) = _
    rw [K₂_eq (by omega) he (shift_pos hn s) (shift_pos hn t) (shift_pos hn a) (shift_pos hn b),
      ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
    unfold k LZ
    ring
  rw [heq,norm_mul,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (hr s t a b) (by positivity))
  rw [Real.mul_rpow (height_pos _ _).le (height_pos _ _).le]
  have h := mul_le_mul (haN s t) (hbN a b)
    (by have := height_pos a b; positivity) ((by have := height_pos s t; positivity :
      0 ≤ ‖f s*g t*LZ N s t‖ * height s t^(1/8:ℝ)).trans (haN s t))
  apply le_trans _ ((mul_le_mul_of_nonneg_left h residueCost_pos.le).trans ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

theorem I₂_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {n : ι → ℕ} {f g u v : ℝ → ℂ} {m k : ℂ} (hf : Decay f) (hg : Decay g)
    (hu : Decay u) (hv : Decay v) (hp : Pair f g m) (hq : Pair u v k)
    (h : Tendsto n l atTop) (he : ∀ᶠ i in l, 2 ∣ n i) :
    Tendsto (fun i => (Real.log (n i):ℂ)^2 * I₂ f g u v (n i)/singularSeries (n i))
      l (𝓝 (m*k)) := by
  let F := fun i p => twiceWeight f g u v p * M₂ (n i) p
  let P := fun p : Plane => weight f g p * form p.1 p.2
  let Q := fun p : Plane => weight u v p * form p.1 p.2
  have hh : Tendsto (fun i => four (F i)) l (𝓝 (four (fun p => P p.1*Q p.2))) := by
    apply four_dct
    · intro i
      exact ((weight_measurable hf hg).comp_fst.mul
        (weight_measurable hu hv).comp_snd).mul (measurable_M₂ _).aestronglyMeasurable
    · obtain ⟨C,hC⟩ := M₂_weight hf hg hu hv
      exact ⟨C,(he.and (h.eventually hC)).mono fun _ hi => hi.2 hi.1⟩
    · intro p
      have ht := (K₂_limit h he p.1.1 p.1.2 p.2.1 p.2.2).const_mul (twiceWeight f g u v p)
      rw [show P p.1*Q p.2 = twiceWeight f g u v p *
        (form p.1.1 p.1.2 * form p.2.1 p.2.2) by unfold P Q twiceWeight; ring]
      exact ht
  rw [four_split P Q,show twice P = m from hp.eval,show twice Q = k from hq.eval] at hh
  apply hh.congr
  intro i
  let G := fun p : Four => twiceWeight f g u v p * K₂ (n i)
    (shift (n i) p.1.1) (shift (n i) p.1.2) (shift (n i) p.2.1) (shift (n i) p.2.2)
  change four (F i) = (Real.log (n i):ℂ)^2 * four G / singularSeries (n i)
  rw [mul_div_right_comm,← four_mul]
  apply congrArg four
  funext p
  unfold F G M₂
  ring

end SpectralChen.Mellin
