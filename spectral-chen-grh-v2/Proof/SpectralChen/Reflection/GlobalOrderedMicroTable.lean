import SpectralChen.Reflection.GlobalOrderedMicroPrice
/-! Long character sums on the full small-scale packet table. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Lower (Row Quote J)
open Real SignedReflection.Targets
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {c : Cell} {p : Row}

theorem verified_price {w : Quote} (hm : Matches c p) (hg : good p w) :
    7.18 ≤ c.lo ∧ c.Y ≤ c.U ∧ c.hi ≤ 1.7*c.lo ∧
    80 ≤ left p ∧ left p ≤ right p ∧
    (left p:ℝ)/16 = c.lo ∧ c.hi = (right p:ℝ)/16 ∧
    ∃ L, Price c.lo c.hi ((w.m:ℝ)/1000000) ((w.a:ℝ)/1000000) ((w.b:ℝ)/1000000) L := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hshape⟩ := hg
  have hl : 80 ≤ left p := by omega
  have hr : left p ≤ right p := by omega
  replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
  replace h₂ := congrArg (fun n : ℕ => (n:ℝ)) h₂
  replace h₃ := congrArg (fun n : ℕ => (n:ℝ)) h₃
  replace h₄ := (Nat.cast_le (α:=ℝ)).mpr h₄
  replace h₅ := (Nat.cast_le (α:=ℝ)).mpr h₅
  replace h₆ := (Nat.cast_le (α:=ℝ)).mpr h₆
  replace h₇ := (Nat.cast_le (α:=ℝ)).mpr h₇
  replace h₈ := (Nat.cast_le (α:=ℝ)).mpr h₈
  replace h₉ := (Nat.cast_le (α:=ℝ)).mpr h₉
  replace h₁₀ := (Nat.cast_le (α:=ℝ)).mpr h₁₀
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  obtain ⟨hh,hb₀,hy,hz⟩ := hm
  have hu' : (left p:ℝ)/16 = c.lo := by rw [Cell.lo,hy,hh]; linarith only [h₂]
  have hv' : c.hi = (right p:ℝ)/16 := by
    rw [Cell.hi,Cell.U,hb₀,hz,hy,hh]
    linarith only [h₂,h₃]
  have hu : 7.18 ≤ c.lo := by linarith only [hu',h₁]
  have hu₀ : 0 < c.lo := by linarith only [hu]
  have hU : c.Y ≤ c.U := by rw [Cell.U,hb₀,hz,hy]; linarith only [h₄]
  have hv : 0 < c.hi := by
    rw [hv']; exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have hh' : 2/c.lo ≤ (w.h:ℝ)/1000000 := by
    rw [div_le_iff₀ hu₀,← hu']
    linarith only [h₅]
  have hratio : c.hi ≤ (w.r:ℝ)/1000000*c.lo := by
    rw [hv',← hu']
    linarith only [h₆]
  obtain ⟨L,hL⟩ := choose hshape hh'
  refine ⟨hu,hU,?_,hl,hr,hu',hv',L,Middle.ratio_le hu₀ hv hratio ?_,?_,?_,by positivity,hL⟩
  · exact hratio.trans (mul_le_mul_of_nonneg_right (by linarith only [h₇]) hu₀.le)
  · linarith only [h₈]
  · linarith only [h₉]
  linarith only [h₁₀,pow_le_pow_left₀ (by positivity) hh' 2]

def intercept (p : Row) :=
    606*(quote p).a+210*(quote p).b+244500000+Lower.up (Shell.M (left p) (right p)) 2

lemma intercept_le (p : Row) :
    0.606*((quote p).a:ℝ)/1000000 + 0.21*((quote p).b:ℝ)/1000000 + 0.2445 +
    (Shell.M (left p) (right p):ℝ)/10^9/2 ≤ (intercept p:ℝ)/10^9 := by
  have h := Grid.up_le (Shell.M (left p) (right p)) 2 (by decide)
  have he (n : ℕ) : Lower.up n 2 = Grid.up n 2 := by
    unfold Lower.up Grid.up
    rw [show n+2-1=n+(2-1) by omega]
  rw [intercept,he]
  push_cast at h ⊢
  linarith only [h]

theorem T5 (g : GRH) (hp : p ∈ rows) (hm : Matches c p) (d : ℕ) :
    c.T5 d (J (quote p)) ((intercept p:ℝ)/10^9) := by
  have h := of_decide_eq_true (List.all_eq_true.mp checked.2 p hp)
  obtain ⟨hu,hU,hr,hi,hj,hi',hj',L,hL⟩ := verified_price hm h
  exact c.micro_T5 g hm.1 hu hU hi hj hi'.le hj'.le hr hL
    (by unfold J; linarith only) (by linarith only [intercept_le p]) d

end SpectralChen.Intervals.Rows.Ordered.Micro
