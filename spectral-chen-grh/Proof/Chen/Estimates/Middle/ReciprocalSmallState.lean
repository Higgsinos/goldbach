import Chen.Estimates.Upper.ReciprocalFastLog
import SpectralChen.Reflection.GlobalOrderedGridTail

noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Intervals.Rows.Ordered.Grid
open Window.Fast
set_option maxHeartbeats 1200000
variable {a b : ℝ} {n k d l r : ℕ}

lemma log_ratio (ha : 0 < a) (hab : a ≤ b) :
    2*(b-a)/(b+a) ≤ log b-log a := by
  have hb := ha.trans_le hab
  let f := fun t => log t - 2*(t-a)/(t+a)
  have h : ∀ t ∈ Set.Ici a, HasDerivAt f ((t-a)^2/(t*(t+a)^2)) t := by
    intro t ht
    have hp := ha.trans_le ht
    have hi := hasDerivAt_id' t
    have h₀ := (((hi.sub_const a).const_mul 2).div (hi.add_const a) (by positivity))
    unfold f
    convert (hasDerivAt_log hp.ne').sub h₀ using 1
    simp
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hp := ha.trans_le (show a ≤ t from interior_subset ht)
    rw [(h t (interior_subset ht)).deriv]
    positivity
  have he := hm (Set.mem_Ici.mpr le_rfl) hab hab
  simp only [f,sub_self,mul_zero,zero_div,sub_zero] at he
  linarith only [he]

lemma mid_debit (ha : 3 < a) :
    2/((a-1)*log (a-1)) ≤ log (log a)-log (log (a-2)) := by
  have ha₁ : 0 < a := by linarith
  have ha₂ : 0 < a-2 := by linarith
  have ha₃ : 0 < a-1 := by linarith
  have hl := log_pos (by linarith : 1 < a-2)
  have hu := log_pos (by linarith : 1 < a)
  have hm := log_pos (by linarith : 1 < a-1)
  have h₁ := log_ratio ha₂ (show a-2 ≤ a by linarith)
  have h₂ : log a + log (a-2) ≤ 2*log (a-1) := by
    rw [←log_mul ha₁.ne' ha₂.ne',show 2*log (a-1) = log ((a-1)^2) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    nlinarith
  have h₃ := log_le_log ha₂ (show a-2 ≤ a by linarith)
  apply le_trans _ (log_ratio hl h₃)
  rw [show 2 / ((a-1)*log (a-1)) = 2*(2/(a-1))/(2*log (a-1)) by field_simp]
  apply div_le_div₀ (by linarith) _ (by positivity) h₂
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ h₁
  exact le_of_eq (by field_simp;ring)

def State (n b : ℕ) : Prop := ∀ u, log n ≤ u → Cap (log n) u (b/scale)

lemma odd_gap (hn : 3 < n) (ho : n%2=1) (hu : log (↑(n-2:ℕ):ℝ) ≤ a)
    {p : ℕ} (hp : p.Prime) (he : exp a < p) : n ≤ p := by
  have h₀ : 0 < (↑(n-2:ℕ):ℝ) := by exact_mod_cast (show 0 < n-2 by omega)
  have h : n-2 < p := by exact_mod_cast ((log_le_iff_le_exp h₀).mp hu).trans_lt he
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

lemma backward (hn : 3 < n) (ho : n%2=1)
    (hd : d = 0 ∨ 1 < d ∧ d < n ∧ n%d = 0) (h : State n r)
    (ha : 0 < a) (hu : log (↑(n-2:ℕ):ℝ) ≤ a)
    (he : (r:ℝ)/scale + (charge n d:ℝ)/scale - (log (log n)-log a) ≤ (l:ℝ)/scale) :
    ∀ v, a ≤ v → Cap a v (l/scale) := by
  intro v hv s hs
  have h₁ := log_le_log ha hv
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : (0:ℝ) ≤ l/scale := by positivity
  rcases le_or_gt (log n) v with hl|hl
  · have h₂ := h v hl (s.erase n) (by
      intro p hps
      obtain ⟨h₀,hp'⟩ := mem_erase.mp hps
      obtain ⟨hpp,hp₁,hp₂⟩ := hs p hp'
      have hle := odd_gap hn ho hu hpp hp₁
      rw [exp_log hp]
      exact ⟨hpp,by exact_mod_cast (show n < p by omega),hp₂⟩)
    by_cases hj : n ∈ s
    · rw [←sum_erase_add _ _ hj]
      linarith only [he,h₂,charge_le (by omega) (hs n hj).1 hd]
    · rw [erase_eq_of_notMem hj] at h₂
      linarith only [he,h₂,show (0:ℝ) ≤ charge n d/scale by positivity]
  · have hem : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp'
      obtain ⟨hpp,hp₁,hp₂⟩ := hs p hp'
      have hle := Nat.cast_le (α := ℝ) |>.mpr (odd_gap hn ho hu hpp hp₁)
      exact ((lt_log_iff_exp_lt hp).mp hl).not_ge (hle.trans hp₂)
    rw [hem,sum_empty]
    linarith only [h₁,hq]

end SignedReflection.Reciprocal.Small
