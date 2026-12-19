import Chen.Estimates.Middle.ReciprocalTinyMain
import Chen.Estimates.Upper.ReciprocalReflectShape
import SpectralChen.Reflection.GlobalOrderedLowerPacket

noncomputable section
namespace SignedReflection.Reciprocal.S45
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Intervals.Rows.Ordered Real
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

def sizes (r : Row) : Bool := decide
  (5376 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ 7168 ∧ 20*r.hi ≤ 21*r.lo ∧
  512 ≤ r.iz ∧ 10*r.iz ≤ r.lo ∧ r.lo+10 ≤ 5*r.iy ∧
  r.iy < r.lo ∧ 9*2^52 ≤ 64*r.m)

theorem all_sizes : rows.all sizes = true := by decide +kernel

structure Shape (r : Row) : Prop where
  base : 42 ≤ r.left
  high : (r.hi:ℝ)/128 ≤ 56
  height : (r.hi:ℝ)/128 ≤ 1.05*r.left
  zmin : 4 ≤ (r.iz:ℝ)/128
  zmax : (r.iz:ℝ)/128 ≤ r.left/10
  leftlong : r.left/5 ≤ (r.iy:ℝ)/128-1/64
  short : (r.iy:ℝ)/128 < r.left
  mass : 0.140625 ≤ val r.m
  bmin : 42 ≤ (r.hi:ℝ)/128

variable {r : Row}

lemma shape (hr : r ∈ rows) : Shape r := by
  have h := List.all_eq_true.mp all_sizes r hr
  unfold sizes at h
  obtain ⟨a,a',b,c,d,e,f,g,n⟩ := of_decide_eq_true h
  have h₁ : (5376:ℝ) ≤ r.lo := by exact_mod_cast a
  have h₂ : (r.hi:ℝ) ≤ 7168 := by exact_mod_cast b
  have h₃ : 20*(r.hi:ℝ) ≤ 21*r.lo := by exact_mod_cast c
  have h₄ : (512:ℝ) ≤ r.iz := by exact_mod_cast d
  have h₅ : 10*(r.iz:ℝ) ≤ r.lo := by exact_mod_cast e
  have h₆ : (r.lo:ℝ)+10 ≤ 5*r.iy := by exact_mod_cast f
  have h₇ : (r.iy:ℝ) < r.lo := by exact_mod_cast g
  have h₈ : (9:ℝ)*2^52 ≤ 64*r.m := by exact_mod_cast n
  have h₉ : (r.lo:ℝ) ≤ r.hi := by exact_mod_cast a'
  constructor
  · unfold S09.Row.left; linarith only [h₁]
  · linarith only [h₂]
  · unfold S09.Row.left; linarith only [h₃]
  · linarith only [h₄]
  · unfold S09.Row.left; linarith only [h₅]
  · unfold S09.Row.left; linarith only [h₆]
  · unfold S09.Row.left; linarith only [h₇]
  · rw [S09.Row.val_eq, le_div_iff₀ (by positivity : (0:ℝ) < 2^52)]
    linarith only [h₈]
  · linarith only [h₁,h₉]

def cell (hr : r ∈ rows) : Cell where
  Z := r.iz/128
  Y := r.iy/128
  b := r.hi/128
  h := 1/64
  hpos := by norm_num
  bmin := by linarith only [(shape hr).bmin]
  zy := by
    have h := shape hr
    linarith only [h.zmax,h.leftlong,h.base]

lemma fits (hr : r ∈ rows) : Window.Fast.Fits (cell hr) r.hi r.iz r.iy := ⟨rfl,rfl,rfl,rfl⟩

def agrees (r : Row) (p : Lower.Row) := decide (
  400*r.hi = 128*p.hi ∧ r.iz = 8*p.iz ∧ r.iy = 8*p.iy ∧
  (Lower.quote p).a + (Lower.quote p).b ≤ 984000)

theorem all_agree : rows.all (fun r => Shell.current.any (agrees r)) = true := by decide +kernel

theorem enough : Shell.fees.all (fun f => decide (f.d ≤ 220000000)) = true := by decide +kernel

lemma price (G : Targets.GRH) (hr : r ∈ rows) (N : ℕ) :
    (∃ J : ℝ, 0 ≤ J ∧ J ≤ 0.492 ∧ ∀ d, (cell hr).T5 d J 0.961) ∧
    SpectralChen.Intervals.Fourier.spacing ((cell hr).short N) (cell hr).Q ≤
      0.22 * exp ((cell hr).b-2*(cell hr).Y) := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp all_agree r hr)
  unfold agrees at h
  obtain ⟨hh,hz,hy,hj⟩ := of_decide_eq_true h
  have hm : Lower.Matches (cell hr) p := by
    have h₁ : 400*(r.hi:ℝ) = 128*p.hi := by exact_mod_cast hh
    have h₂ : (r.iz:ℝ) = 8*p.iz := by exact_mod_cast hz
    have h₃ : (r.iy:ℝ) = 8*p.iy := by exact_mod_cast hy
    exact ⟨rfl,show (r.hi:ℝ)/128 = p.hi/400 by linarith,
      show (r.iy:ℝ)/128 = p.iy/16 by linarith,show (r.iz:ℝ)/128 = p.iz/16 by linarith⟩
  refine ⟨⟨_,by unfold Lower.J;positivity,?_,Shell.T5 G hp hm⟩,?_⟩
  · have h₄ : ((Lower.quote p).a:ℝ) + (Lower.quote p).b ≤ 984000 := by exact_mod_cast hj
    unfold Lower.J
    linarith
  obtain ⟨f,hf,hfit⟩ := (Shell.ticket hp).2
  have hd : f.d ≤ 220000000 := of_decide_eq_true (List.all_eq_true.mp enough f hf)
  apply (Shell.T9 G hf hfit hm N).2.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [show (f.d:ℝ) ≤ 220000000 by exact_mod_cast hd]

end SignedReflection.Reciprocal.S45
