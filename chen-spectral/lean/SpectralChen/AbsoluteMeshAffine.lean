import SpectralChen.AbsoluteMeshRowScore
import SpectralChen.AbsoluteMeshPhi
import SpectralChen.AbsoluteMeshScale

/-! Affine interpolation of all row quantities in grid coordinates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

def e (i j : Corner) : ℝ := if j = i then 1 else 0
theorem e_bary (i : Corner) : Barycentric (e i) := by
  constructor
  · intro j; unfold e; split <;> norm_num
  simp [e]

theorem blend_poly {f : (Corner → ℝ) → ℝ} (h : Poly 1 f)
    {l : Corner → ℝ} (hl : Barycentric l) :
    blend l (fun i => f (e i)) = f l := by
  induction h with
  | mono a b c h =>
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | omega | simp [term,e,blend,hl.total]
  | add ha hb iha ihb =>
    dsimp only
    rw [← iha,← ihb]
    simp [blend,mul_add,Finset.sum_add_distrib]
  | scale k h ih =>
    dsimp only
    rw [← ih,blend,blend,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | congr h he ih =>
    refine Eq.trans ?_ (ih.trans (he l hl))
    exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [he _ (e_bary i)]

theorem vertex_coords (c : Cell) (i : Corner) :
    ((vertex c i).x:ℝ) = X c (e i) ∧ ((vertex c i).y:ℝ) = Y c (e i) ∧
      ((vertex c i).z:ℝ) = Z c (e i) := by
  fin_cases i <;> simp [vertex,X,Y,Z,e]

def val (c : Cell) (t : ℤ) (i : Corner) : ℝ :=
  (x1 1 t (vertex c i).x (vertex c i).y (vertex c i).z : ℝ)

theorem at_vertex (c : Cell) (t : ℤ) (i : Corner) :
    val c t i = fi t (X c (e i)) (Y c (e i)) (Z c (e i)) := by
  obtain ⟨hx,hy,hz⟩ := vertex_coords c i
  rw [val,x1_eq (by norm_num) (a:=X c (e i)) (b:=Y c (e i)) (c:=Z c (e i))
    (by simpa using hx) (by simpa using hy) (by simpa using hz)]
  simp

theorem val_eq {c : Cell} (hc : Valid c) (t : ℤ) (ht : 0 ≤ (t:ℝ)) (hu : (t:ℝ) ≤ 60)
    {l : Corner → ℝ} (hl : Barycentric l) :
    blend l (val c t) = 60 * Wave.X (pieces c l) (t/60) := by
  rw [show val c t = _ from funext (at_vertex c t),blend_poly (fi_poly hc t) hl,
    fi_eq (coord_total c hc hl) ht hu]
  rfl

def ca (c : Cell) (i : Corner) : ℝ := (data c i).1
def cb (c : Cell) (i : Corner) : ℝ := (data c i).2.1
def cd (c : Cell) (i : Corner) : ℝ := (data c i).2.2
def cu (c : Cell) (i : Corner) : ℝ := (proposal c i).1
def cv (c : Cell) (i : Corner) : ℝ := (proposal c i).2

def checks (c : Cell) := ∀ i, passed c i = true

theorem proposed {c : Cell} (h : checks c) (i : Corner) :
    Feasible (ca c i) (cb c i) (cd c i) (cu c i) (cv c i) := by
  have ht := h i
  simp only [passed,test,decide_eq_true_eq] at ht
  rcases ht with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  constructor
  · unfold ca; exact_mod_cast h₁
  · unfold cb; exact_mod_cast h₂
  · unfold cd; exact_mod_cast h₃
  · unfold cu; exact_mod_cast h₄
  · unfold cv; exact_mod_cast h₅
  · unfold cv cu; exact_mod_cast h₆
  · unfold cu ca cb; exact_mod_cast h₇
  unfold cv cd cu; exact_mod_cast h₈

theorem data_eq (c : Cell) (i : Corner) :
    ca c i = 10000 * val c 6 i ∧ cb c i = 10000 * val c 24 i ∧
    cd c i = 10000 * (2 * val c 6 i + val c 9 i + 2 * val c 12 i) := by
  simp [ca,cb,cd,data,samples,val]

theorem affine_data {c : Cell} (hc : Valid c) {l : Corner → ℝ} (hl : Barycentric l) :
    blend l (ca c) = 600000 * Wave.X (pieces c l) Wave.a ∧
    blend l (cb c) = 600000 * Wave.X (pieces c l) b₀ ∧
    blend l (cd c) = 600000 * (2*Wave.X (pieces c l) Wave.a +
      Wave.X (pieces c l) Wave.c + 2 * Wave.X (pieces c l) (1/5)) := by
  have h₁ := val_eq hc 6 (by norm_num) (by norm_num) hl
  have h₂ := val_eq hc 24 (by norm_num) (by norm_num) hl
  have h₃ := val_eq hc 9 (by norm_num) (by norm_num) hl
  have h₄ := val_eq hc 12 (by norm_num) (by norm_num) hl
  norm_num [blend,Fin.sum_univ_succ,Wave.a,Wave.c,b₀] at h₁ h₂ h₃ h₄ ⊢
  simp only [(data_eq c _).1,(data_eq c _).2.1,(data_eq c _).2.2]
  constructor
  · linarith only [h₁]
  constructor
  · linarith only [h₂]
  linarith only [h₁,h₃,h₄]

theorem interpolated {c : Cell} (hc : Valid c) (h : checks c)
    {l : Corner → ℝ} (hl : Barycentric l) :
    (blend l (cv c)/600000)^2 ≤ Phi₀ (pieces c l) := by
  have hf := blendFeasible hl (proposed h)
  obtain ⟨ha,hb,hd⟩ := affine_data hc hl
  apply witness_phi hf
  · rw [ha,Wave.A,div_pow,Real.sq_sqrt Wave.a_pos.le]
    have := Wave.a_pos
    field_simp
  · rw [ha,hb,Wave.A,B₀,div_mul_div_comm,Real.mul_self_sqrt Wave.a_pos.le]
    have := Wave.a_pos
    field_simp
  rw [hd,Absolute.D,div_pow,Real.sq_sqrt (by norm_num)]
  ring

end SpectralChen.Absolute.Mesh

