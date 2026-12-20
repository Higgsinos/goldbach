import Second.Frames.MiddleInteger
import Chen.Estimates.Upper.ReciprocalFastLog

/-! Upper integer logarithms via binary normalization and the elementary
rational logarithm bound. No per-integer logarithm table is required. -/
open Real
namespace Second.Frames
noncomputable section
open SignedReflection.Reciprocal.Window.Fast (logval logval_bound D D_pos)

def middleLog (n : ℕ) : ℕ :=
  middleScale*(n.log2*logval 1 2+logval (2^n.log2) n)/D+1

theorem middleLog_read {n : ℕ} (hn : 0< n) : log (n:ℝ)≤(middleLog n:ℝ)/middleScale := by
  let j:=n.log2
  let a:=2^j
  have ha : 0< a := by unfold a; positivity
  have han : a≤ n := Nat.log2_self_le hn.ne'
  have hl:=logval_bound ha han
  have h2:=logval_bound (a:=1) (b:=2) (by decide) (by decide)
  norm_num at h2
  have hlog : log (a:ℝ)=(j:ℝ)*log 2 := by unfold a; push_cast; rw [log_pow]
  have he : log (n:ℝ)=log (a:ℝ)+log ((n:ℝ)/a) := by
    rw [log_div (by positivity) (by positivity)]; ring
  have hh:=add_le_add (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j)) hl
  have hscale : (0:ℝ)< middleScale := by norm_num
  have hceil:=ceilNat_upper (a:=middleScale*(j*logval 1 2+logval a n)) (b:=D) (show 0< D by exact_mod_cast D_pos)
  rw [he,hlog]
  refine hh.trans ?_
  calc
    _ = ((middleScale*(j*logval 1 2+logval a n):ℕ):ℝ)/D/middleScale := by
      push_cast
      field_simp [hscale.ne',D_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hceil hscale.le

end
end Second.Frames


