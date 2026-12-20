import Second.Frames.GroupedMoments
import Second.Frames.ConductorBlocks

/-! The complete character block is estimated with the individual base
conductor before the short orthogonality and Mellin integrations. -/
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)

variable (c : Cell) {k l N : ℕ} [NeZero k] [NeZero l] [NeZero (k*l)]

theorem tensor_long_individual (hl : ∀ r∈c.long,r.Coprime (k*l))
    (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ l) (hp : tensor ψ χ≠1) (τ : ℝ)
    {J B : ℝ} (hJ : 0≤J) (ht : c.T5 (k*l) J B) :
    ‖twist c.long (c.smooth τ) (tensor ψ χ)‖≤
      B+J*log (ψ.conductor:ℝ)+J*(log l+log (4+|τ|)) := by
  let η:=tensor ψ χ
  have hη : η.conductor∈(k*l).divisors.erase 1 := mem_erase.mpr
    ⟨mt eq_one_iff_conductor_eq_one.mpr hp, Nat.mem_divisors.mpr ⟨η.conductor_dvd_level,NeZero.ne _⟩⟩
  have hc:=ht τ η.conductor hη η.primitiveCharacter (mem_filter.mpr ⟨mem_univ _,η.primitiveCharacter_isPrimitive⟩)
  have he:=Rectangle.twist_changeLevel η.conductor_dvd_level η.primitiveCharacter hl (c.smooth τ)
  rw [changeLevel_primitiveCharacter] at he
  change ‖twist c.long (c.smooth τ) η‖≤_
  rw [he]
  have hdiv : η.conductor∣ψ.conductor*l := lift_conductor_dvd ψ χ ψ.conductor (dvd_refl _)
  have hp0 : 0<ψ.conductor := Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level (NeZero.pos k)
  have hη0 : 0<η.conductor := Nat.pos_of_mem_divisors (mem_erase.mp hη).2
  have hle : η.conductor≤ψ.conductor*l := Nat.le_of_dvd (Nat.mul_pos hp0 (NeZero.pos l)) hdiv
  have hlog:=log_le_log (mul_pos (by exact_mod_cast hη0) (by positivity : (0:ℝ)<4+|τ|))
    (mul_le_mul_of_nonneg_right (show (η.conductor:ℝ)≤(ψ.conductor:ℝ)*l by exact_mod_cast hle) (by positivity : 0≤4+|τ|))
  have hpR : (0:ℝ)<ψ.conductor := by exact_mod_cast hp0
  have heR : (0:ℝ)<η.conductor := by exact_mod_cast hη0
  have hlR : (0:ℝ)<l := by exact_mod_cast NeZero.pos l
  have htR : (0:ℝ)<4+|τ| := by positivity
  rw [log_mul heR.ne' htR.ne',log_mul (mul_pos hpR hlR).ne' htR.ne',log_mul hpR.ne' hlR.ne'] at hlog
  rw [log_mul heR.ne' htR.ne'] at hc
  exact hc.trans (by linarith only [mul_le_mul_of_nonneg_left hlog hJ])

theorem complete_group_price (hN : 0<N) (hz : 2≤c.z) (hkl : k.Coprime l) (hodd : Odd (k*l))
    (hl : ∀ r∈c.long,r.Coprime (k*l)) {J B R₂ R₄ : ℝ}
    (hJ : 0≤J) (hB : 0≤B) (h₂ : 0≤R₂) (h₄ : 0≤R₄)
    (ht : c.T5 (k*l) J B)
    (h2 : (∑ ψ : DirichletCharacter ℂ k,(B+J*log (ψ.conductor:ℝ))^2)≤(k.totient:ℝ)*R₂^2)
    (h4 : (∑ ψ : DirichletCharacter ℂ k,(B+J*log (ψ.conductor:ℝ))^4)≤(k.totient:ℝ)*R₄^2) :
    (∑ χ∈(univ : Finset (DirichletCharacter ℂ (k*l))).erase 1,‖complexMass c N (fun n=>χ n)‖)≤
      c.b/4*((k*l).totient:ℝ)*c.cost N (k*l)*(√(N:ℝ)*
      (Moment.price (R₂+J*log l) J+0.259*max 0 (R₄-R₂^2))) := by
  let F := pairCharacters hkl
  let C (ψ : DirichletCharacter ℂ k) := B+J*log (ψ.conductor:ℝ)
  let x (τ : ℝ) := J*(log l+log (4+|τ|))
  let R (τ : ℝ) (χ : DirichletCharacter ℂ (k*l)) := (C (F.symm χ).1+x τ)^2
  let E:=max 0 (R₄-R₂^2)
  have hx (τ : ℝ) : 0≤x τ := by
    unfold x
    exact mul_nonneg hJ (add_nonneg (log_natCast_nonneg l) (log_nonneg (by linarith [abs_nonneg τ])))
  have hC (ψ : DirichletCharacter ℂ k) : 0≤C ψ := by unfold C; exact add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))
  have hR (τ : ℝ) (χ : DirichletCharacter ℂ (k*l)) (hχ : χ≠1) : ‖twist c.long (c.smooth τ) χ‖^2≤R τ χ := by
    let ψ:=(F.symm χ).1
    let η:=(F.symm χ).2
    have he : tensor ψ η=χ := F.apply_symm_apply χ
    have ht' := tensor_long_individual c hl ψ η (by rwa [he]) τ hJ ht
    rw [he] at ht'
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖twist c.long (c.smooth τ) χ‖≤C ψ+x τ from ht') 2
  have hmoment (τ : ℝ) : (∑ χ : DirichletCharacter ℂ (k*l),(R τ χ)^2)≤((k*l).totient:ℝ)*(groupedMajor (R₂+J*log l) J E τ)^2 := by
    have he : (∑ χ : DirichletCharacter ℂ (k*l),(R τ χ)^2)=
        (l.totient:ℝ)*(∑ ψ : DirichletCharacter ℂ k,(C ψ+x τ)^4) := by
      rw [←Equiv.sum_comp F]
      simp only [R,Equiv.symm_apply_apply]
      simp_rw [show ∀ y:ℝ,(y^2)^2=y^4 by intro y; ring]
      rw [Fintype.sum_prod_type]
      simp only [sum_const,nsmul_eq_mul]
      have hc : Fintype.card (DirichletCharacter ℂ l)=l.totient := by
        rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      rw [card_univ,hc,mul_sum]
    rw [he]
    have hc : Fintype.card (DirichletCharacter ℂ k)=k.totient := by
      rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have h2' : (∑ ψ,C ψ^2)≤(Fintype.card (DirichletCharacter ℂ k):ℝ)*R₂^2 := by rw [hc]; exact h2
    have h4' : (∑ ψ,C ψ^4)≤(Fintype.card (DirichletCharacter ℂ k):ℝ)*R₄^2 := by rw [hc]; exact h4
    have M:=base_fourth_mean C hC h₂ h₄ (hx τ) h2' h4'
    rw [hc] at M
    have htot : ((k*l).totient:ℝ)=(k.totient:ℝ)*(l.totient:ℝ) := by rw [Nat.totient_mul hkl,Nat.cast_mul]
    have he' : R₄+2*R₂*x τ+(x τ)^2≤groupedMajor (R₂+J*log l) J E τ := by
      unfold groupedMajor Moment.major x E
      have h:=le_max_right 0 (R₄-R₂^2)
      nlinarith only [h]
    have hx0:=hx τ
    have hs :=pow_le_pow_left₀ (show 0≤R₄+2*R₂*x τ+(x τ)^2 by positivity) he' 2
    exact (mul_le_mul_of_nonneg_left M (Nat.cast_nonneg _)).trans (by rw [htot]; nlinarith only [mul_le_mul_of_nonneg_left hs (show 0≤(k.totient:ℝ)*(l.totient:ℝ) by positivity)])
  exact grouped_T8_T9 c hN hz hodd (add_nonneg h₂ (mul_nonneg hJ (log_natCast_nonneg _))) hJ (le_max_left _ _) R hR hmoment

end
end Second.Frames
