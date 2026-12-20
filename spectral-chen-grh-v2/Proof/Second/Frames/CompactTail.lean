import Second.Frames.CompactEuler
import Second.Frames.TraceNormalize

/-! Telescoping tails on the odd positive indices. The use of oddness
retains the desired constants beyond the last explicitly checked primes. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem diff_tel (f : ℕ → ℝ) (U : ℕ) (hU : 149≤U) :
    ∑ n∈Icc 150 U,(f (n-1)-f n) = f 149-f U := by
  induction U,hU using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : Icc 150 (n+1)=insert (n+1) (Icc 150 n) := by
      ext p; simp only [mem_Icc,mem_insert]; omega
    rw [he,sum_insert (by simp),ih,Nat.add_sub_cancel]
    ring

theorem odd_tail (P : Finset ℕ) {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,Odd p ∧ 301≤p ∧ p≤2*U+1) (w : ℕ → ℝ) (f : ℕ → ℝ)
    (hw : ∀ n≥150, w (2*n+1)≤f (n-1)-f n)
    (hwn : ∀ n≥150,0≤w (2*n+1)) (hf : 0≤f U) :
    ∑ p∈P,w p≤f 149 := by
  let F (p : ℕ):=p/2
  have hdec (p : ℕ) (hp : p∈P) : p=2*F p+1 := by
    obtain ⟨j,hj⟩:=(hP p hp).1
    dsimp [F]
    omega
  have hinj : Set.InjOn F ↑P := by
    intro p hp q hq h
    rw [hdec p hp,hdec q hq,h]
  have hmap : P.image F⊆Icc 150 U := by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hn
    have hh:=hP p hp
    have hd:=hdec p hp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine (sum_le_sum_of_injOn F hinj hmap (fun p hp=>?_)
    (fun n hn _ => (hwn n (mem_Icc.mp hn).1).trans (hw n (mem_Icc.mp hn).1))).trans ?_
  · have hh:=hP p hp
    have hd:=hdec p hp
    have h:=hw (F p) (by omega)
    nth_rw 1 [hd]
    exact h
  · rw [diff_tel f U hU]
    linarith

def eulerTail (n : ℕ) : ℝ := 1/(2*(n:ℝ)+1)
def rootTail (n : ℕ) : ℝ := 2.01/√(2*(n:ℝ)+1)
def logTail (n : ℕ) : ℝ := (1/2)*(1+log (2*(n:ℝ)))/(2*(n:ℝ))

theorem euler_tail_local (n : ℕ) (hn : 150≤n) :
    2/((2*(n:ℝ)+1)*(2*(n:ℝ)+1-2))≤eulerTail (n-1)-eulerTail n := by
  have hn' : (150:ℝ)≤n := by exact_mod_cast hn
  unfold eulerTail
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp [show (2*(n:ℝ)+1)≠0 by linarith,show (2*((n:ℝ)-1)+1)≠0 by linarith,
    show 2*(n:ℝ)+1-2≠0 by linarith]
  ring_nf <;> rfl

theorem root_tail_local (n : ℕ) (hn : 150≤n) :
    2/(√(2*(n:ℝ)+1)*(2*(n:ℝ)+1-2))≤rootTail (n-1)-rootTail n := by
  have hn' : (150:ℝ)≤n := by exact_mod_cast hn
  let a:=√(2*(n:ℝ)-1)
  let b:=√(2*(n:ℝ)+1)
  have ha : 0<a := sqrt_pos.2 (by linarith)
  have hb : 0<b := sqrt_pos.2 (by linarith)
  have ha2 : a^2=2*(n:ℝ)-1 := sq_sqrt (by linarith)
  have hb2 : b^2=2*(n:ℝ)+1 := sq_sqrt (by linarith)
  have hba : b≤1.01*a := by
    have hsq : b^2≤(1.01*a)^2 := by nlinarith only [ha2,hb2,hn']
    nlinarith only [hsq,ha.le,hb.le,mul_nonneg ha.le (sub_nonneg.mpr (show 0≤b by positivity))]
  have hidentity : (1/a-1/b)*(a*b*(a+b))=2 := by
    field_simp [ha.ne',hb.ne']
    nlinarith only [ha2,hb2]
  unfold rootTail
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [show 2*((n:ℝ)-1)+1=2*(n:ℝ)-1 by ring]
  change 2/(b*(2*(n:ℝ)+1-2))≤2.01/a-2.01/b
  rw [show 2*(n:ℝ)+1-2=a^2 by linarith]
  apply le_of_mul_le_mul_left _ (show 0<a*b*(a+b) by positivity)
  rw [show a*b*(a+b)*(2.01/a-2.01/b)=2.01*((1/a-1/b)*(a*b*(a+b))) by ring,hidentity]
  have he : a*b*(a+b)*(2/(b*a^2))=2*(a+b)/a := by
    field_simp [ha.ne',hb.ne'] <;> ring
  rw [he,div_le_iff₀ ha]
  linarith only [hba]

theorem log_tail_local (n : ℕ) (hn : 150≤n) :
    log (2*(n:ℝ)+1)/(2*(n:ℝ))^2≤logTail (n-1)-logTail n := by
  have hn' : (150:ℝ)≤n := by exact_mod_cast hn
  let a:=2*(n:ℝ)-2
  let b:=2*(n:ℝ)
  have ha : 0<a := by dsimp [a]; linarith
  have hb : 0<b := by dsimp [b]; linarith
  have hab : b=a+2 := by dsimp [a,b]; ring
  have hl := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at hl
  have he : b/a-1=2/a := by rw [hab]; field_simp [ha.ne']; ring
  rw [he] at hl
  have hlog : (3/2:ℝ)≤log a := by
    have h : (8:ℝ)≤a := by dsimp [a]; linarith
    have hh:=log_le_log (by norm_num : (0:ℝ)<8) h
    rw [show (8:ℝ)=2^3 by norm_num,log_pow] at hh
    norm_num at hh
    linarith [log_two_gt_d9]
  have hplus := log_le_sub_one_of_pos (show 0<(b+1)/a by positivity)
  rw [log_div (by positivity) ha.ne'] at hplus
  have he' : (b+1)/a-1=3/a := by rw [hab]; field_simp [ha.ne']; ring
  rw [he'] at hplus
  have hcost : log (b+1)/b^2≤log a/(a*b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : a*log (b+1)≤b*log a := by
      have h := mul_le_mul_of_nonneg_left hplus ha.le
      have he : a*(3/a)=3 := by field_simp
      rw [he] at h
      calc
        _≤a*log a+3 := by nlinarith only [h]
        _≤b*log a := by rw [hab]; nlinarith only [hlog]
    nlinarith only [mul_le_mul_of_nonneg_right hh hb.le]
  unfold logTail
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [show 2*((n:ℝ)-1)=a by dsimp [a]; ring]
  change log (b+1)/b^2≤(1/2)*(1+log a)/a-(1/2)*(1+log b)/b
  refine hcost.trans ?_
  have hh := mul_le_mul_of_nonneg_left hl ha.le
  have he : a*(2/a)=2 := by field_simp
  rw [he] at hh
  field_simp [ha.ne',hb.ne']
  nlinarith only [hh,hab]

end
end Second.Frames

