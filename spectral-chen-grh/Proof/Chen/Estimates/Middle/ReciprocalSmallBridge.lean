import Chen.Estimates.Middle.ReciprocalSmallEuler
import SpectralChen.Reflection.GlobalOrderedGridUpper

noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Resolvent Clock SpectralChen.Intervals.Rows.Ordered
open Grid
set_option maxHeartbeats 1400000
variable {u w a d : ℝ}

lemma bridge (g : Targets.GRH) (hu : 9.875 ≤ u) (hw : u ≤ w)
    (ha : 2 < a) (he : a ≤ exp u) (hd : 0.002 + 2/(a-2) ≤ d) :
    (1-d)*u*v (P u ++ seven) ≤ w*v (P w ++ seven) := by
  let s := (P w ++ seven).toFinset
  let f := fun p : ℕ => (p:ℝ) ≤ exp u
  let t := s.filter (fun p => ¬f p)
  have hs (p : ℕ) : p ∈ s ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp w :=
    List.mem_toFinset.trans (mem_seven_four (by linarith))
  have hf : s.filter f = (P u ++ seven).toFinset := by
    ext p
    rw [mem_filter,hs,List.mem_toFinset,mem_seven_four (by linarith : 4 ≤ u)]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h => ⟨⟨h.1,h.2.1,
      h.2.2.trans (exp_le_exp.mpr hw)⟩,h.2.2⟩⟩
  have hp : ∀ p ∈ t, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp w := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨((hs _).mp h).1,not_le.mp h',((hs _).mp h).2.2⟩
  have h₃ : ∀ p ∈ t, 3 ≤ p := fun p h => ((hs _).mp (mem_filter.mp h).1).2.1
  have h₁ := cap g (by linarith [base_bounds.2] : Grid.base ≤ u) hw t hp
  have h₂ := double_tail ha (he.trans (exp_le_exp.mpr hw)) t (fun p h =>
    ⟨he.trans (hp p h).2.1.le,(hp p h).2.2⟩)
  rw [sum_sub_distrib] at h₂
  have hu' : 0 < u := by linarith
  have hw' := hu'.trans_le hw
  have hb : 2 < exp w := ha.trans_le (he.trans (exp_le_exp.mpr hw))
  have h₄ : exp (-d)*u ≤ w*W t := by
    apply (log_le_log_iff (by positivity) (mul_pos hw' (W_pos h₃))).mp
    rw [log_mul (exp_pos _).ne' hu'.ne',log_exp,log_mul hw'.ne' (W_pos h₃).ne']
    linarith only [h₂,h₁,hd,log_W t h₃,show 0 ≤ 1/exp w by positivity,
      show 0 ≤ 1/(exp w-1) by apply div_nonneg zero_le_one; linarith]
  have h₅ : (1-d)*u ≤ w*W t := (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (-d)] : 1-d ≤ exp (-d)) hu'.le).trans h₄
  have hh : W (s.filter f)*W t = W s := prod_filter_mul_prod_filter_not _ f _
  have hh' := W_pos (s:=s.filter f) (fun p h => ((hs _).mp (mem_filter.mp h).1).2.1)
  rw [v_eq_W,v_eq_W,←hf]
  change _ ≤ w*W s
  rw [←hh,mul_left_comm w]
  rw [mul_comm _ (W (s.filter f))]
  exact mul_le_mul_of_nonneg_left h₅ hh'.le

theorem middle_upper (g : Targets.GRH) (hu : 9.875 ≤ u) (hw : u ≤ 13.86) :
    v (P u ++ seven) ≤ 0.743/u := by
  have he : 18999 ≤ exp u := (log_le_iff_le_exp (by norm_num)).mp
    (by change Grid.base ≤ u; linarith [base_bounds.2])
  have h := bridge g hu (show u ≤ Anchor.U by linarith [Anchor.bounds.1])
    (by norm_num) he (by norm_num : 0.002+2/((18999:ℝ)-2) ≤ 0.0022)
  have h' : Anchor.U*v (P Anchor.U ++ seven) ≤ 0.7413 := by
    rw [v_eq_W]
    have hs : 4 ≤ Anchor.U := by linarith [Anchor.bounds.1]
    apply Anchor.upper _ (fun p hp => ((mem_seven_four hs).mp (List.mem_toFinset.mp hp)).2.1)
    intro p hp hp' hp''
    refine List.mem_toFinset.mpr ((mem_seven_four hs).mpr ⟨hp,hp',?_⟩)
    rw [Anchor.U,exp_log (by norm_num)]
    exact_mod_cast hp''
  rw [le_div_iff₀ (by linarith : 0 < u)]
  linarith only [h,h']

theorem upper_tail (g : Targets.GRH) (hu : 13.86 ≤ u) :
    v (P u ++ seven) ≤ 0.7445/u := by
  have hp : 0 < u := by linarith
  rcases le_total 19 u with hh|hh
  · exact (v_upper g hh).trans (div_le_div_of_nonneg_right (by norm_num) hp.le)
  have he : (2:ℝ)^19 ≤ exp u := by
    rw [←log_le_iff_le_exp (by positivity : 0<(2:ℝ)^19),log_pow]
    push_cast
    linarith only [hu,log_two_lt_d9]
  have h := bridge g (by linarith : 9.875 ≤ u) hh
    (by norm_num) he (by norm_num : 0.002+2/((2:ℝ)^19-2) ≤ 0.002005)
  rw [le_div_iff₀ hp]
  linarith only [h,v_upper g (le_refl 19)]

#print axioms middle_upper
#print axioms upper_tail
end SignedReflection.Reciprocal.Small
