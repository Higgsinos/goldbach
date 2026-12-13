import SpectralChen.AbsoluteProfile

/-!
# The two Mellin moments for the auxiliary profile

The profile is 5 on (0,1/10), 3 on (1/10,3/20) and 2 on (3/20,1/5),
before division by √(63/20). Its square has support budget 2/5.
-/
noncomputable section
namespace SpectralChen.Absolute
open Filter Wave SpectralChen.Matrix SpectralChen.Mellin
open scoped Topology

def pD : Cut where
  phi x := (2*max (a-x) 0 + max (c-x) 0 + 2*max (1/5-x) 0) / Real.sqrt (63/20)
  stop := 1/5
  pos := by norm_num
  cont := by fun_prop
  vanish x hx := by
    simp only [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr
      (show a ≤ x from le_trans (by norm_num [a]) hx)), max_eq_right (sub_nonpos.mpr
      (show c ≤ x from le_trans (by norm_num [c]) hx)),mul_zero,add_zero,zero_div]

def DD : Band := ⟨pD,pD⟩

theorem readD (N : ℕ) {m : ℕ} (hm : m ≠ 0) : pD.read N m = D (lengths N m) := by
  simp only [D,X_divisors N hm,Cut.read,Cut.term,pD,Finset.mul_sum,
    ← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem readDD {N m : ℕ} (h : m ∈ center N) : DD.weight N m = D2 N m := by
  simp only [DD,Band.weight,D2,readD N (center_nonzero h),sq]

private def numerator (s : ℝ) : ℂ :=
  2*Mellin.ramp a s + Mellin.ramp c s + 2*Mellin.ramp (1/5) s

private def hatD (s : ℝ) : ℂ := (Real.sqrt (63/20) : ℂ)⁻¹ * numerator s

private theorem transformD : Transform pD hatD := by
  have h₁ := (ramp_decay a).scale 2
  have h₂ := ramp_decay c
  have h₃ := (ramp_decay (1/5)).scale 2
  refine ⟨(((h₁.add h₂).add h₃).scale _),?_⟩
  intro x _
  unfold hatD numerator
  rw [inverse_scale,inverse_sum (h₁.add h₂).integrable h₃.integrable,
    inverse_sum h₁.integrable h₂.integrable,inverse_scale,inverse_scale]
  unfold inverse
  rw [ramp_inverse,ramp_inverse,ramp_inverse]
  simp only [pD]
  push_cast
  ring

private lemma rows {f : ℝ → ℂ} {x y z : ℂ}
    (h₁ : Pair f (Mellin.ramp a) x) (h₂ : Pair f (Mellin.ramp c) y)
    (h₃ : Pair f (Mellin.ramp (1/5)) z) : Pair f numerator (2*x + y + 2*z) :=
  ((h₁.scale_right 2).add_right h₂).add_right (h₃.scale_right 2)

private theorem gramD : Pair hatD hatD ((1:ℝ):ℂ) := by
  have h₁ : a ≤ c := by norm_num [a,c]
  have h₂ : c ≤ 1/5 := by norm_num [c]
  have ha := rows (rr a_pos.le a_pos.le le_rfl) (rr a_pos.le c_pos.le h₁)
    (rr a_pos.le (by norm_num) (h₁.trans h₂))
  have hc := rows (rr_rev a_pos.le h₁) (rr c_pos.le c_pos.le le_rfl)
    (rr c_pos.le (by norm_num) h₂)
  have he := rows (rr_rev a_pos.le (h₁.trans h₂)) (rr_rev c_pos.le h₂)
    (rr (by norm_num) (by norm_num) le_rfl)
  have hp := (((ha.scale_left 2).add_left hc).add_left (he.scale_left 2))
  have hv := (hp.scale_left (Real.sqrt (63/20) : ℂ)⁻¹).scale_right
    (Real.sqrt (63/20) : ℂ)⁻¹
  rw [Mellin.sqrt_sq (by norm_num : (0:ℝ) < 63/20)] at hv
  convert hv using 1 <;> first | rfl | norm_num [a,c]

private theorem d_realizes : Realizes DD hatD hatD :=
  ⟨transformD,transformD,by norm_num [Band.size,DD,pD]⟩

theorem D_pair {f : Matrix.Sample} {x : ℝ} (h : Matrix.Distribution f x) :
    Tendsto (Matrix.bracket f D2) evenInfinity (𝓝 x) := by
  have hv := h.pair (by norm_num [Band.size,DD,pD,gap] : DD.size ≤ 1/2-gap)
    (d_realizes.mellin gramD)
  rw [mul_one] at hv
  refine hv.congr' (Eventually.of_forall fun N => ?_)
  apply pair_eq
  intro m _ y hy
  rw [readDD hy]

theorem D_total :
    Tendsto (Matrix.bracket D2 Matrix.Band.UU.weight) evenInfinity (𝓝 1) := by
  have hu : Pair hatU hatU ((1:ℝ):ℂ) := by simpa using pairUU
  have hk := d_realizes.double realizesUU gramD hu
  rw [mul_one] at hk
  have hv := (dispersion_of_size DD (by norm_num [Band.size,DD,pD])).pair Band.sizes.2.2.1 hk
  refine hv.congr' (Eventually.of_forall fun N => ?_)
  apply pair_eq
  intro m hm y _
  rw [readDD hm]

open SpectralChen.Matrix.Band

theorem D_cross :
    Tendsto (bracket D2 UV.weight) evenInfinity (𝓝 1) := by
  have hu : Pair hatU hatV ((1:ℝ):ℂ) := by simpa using pairUV
  have hk := d_realizes.double realizesUV gramD hu
  rw [mul_one] at hk
  have hv := (dispersion_of_size DD (by norm_num [size,DD,pD])).pair sizes.2.1.le hk
  refine hv.congr' (Eventually.of_forall fun N => ?_)
  apply pair_eq
  intro m hm y _
  rw [readDD hm]

theorem D_square :
    Tendsto (bracket D2 VV.weight) evenInfinity (𝓝 Shape.K) := by
  have hk := realizesVV.double d_realizes pairVV gramD
  rw [mul_one] at hk
  have hv := (dispersion_of_size VV (by norm_num [size,VV,Cut.pV,e,gap])).pair
    (by norm_num [size,DD,pD,gap]) hk
  refine hv.congr' (Eventually.of_forall fun N => ?_)
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [readDD hm]

def comparison : Sample := fun N y => Q ((reflectedWaves N).U y) ((reflectedWaves N).V y)

theorem D_average :
    Tendsto (bracket D2 comparison) evenInfinity (𝓝 (0.51+0.49*Shape.K)) := by
  have h := ((D_total.const_mul 0.09).add (D_cross.const_mul 0.42)).add
    (D_square.const_mul 0.49)
  rw [show (0.09:ℝ)*1+0.42*1=0.51 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [bracket,← mean_mul,← mean_add]
  apply pair_eq
  intro m _ y hy
  rw [(actual hy).2.2.1,(actual hy).2.1,(actual hy).2.2.2.2.2,comparison,Q]
  ring

end SpectralChen.Absolute
