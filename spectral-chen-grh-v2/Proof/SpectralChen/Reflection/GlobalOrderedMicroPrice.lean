import SpectralChen.Reflection.GlobalOrderedMicro
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Lower (Row Quote up J)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def left (p : Row) := p.iy-1
def right (p : Row) := p.hi/25-p.iz-left p

def quote (p : Row) : Quote :=
  let h := up 32000000 (left p)
  let r := up (1000000*right p) (left p)
  let m := max 455000 (up (r^3+1545177448000000000) 12000000000000)
  let a := up (133000000*m+166*h^2) 100000000
  let dp := if 550*h ≤ 119*a then (1600,119) else
    if 500*h ≤ 118*a then (1596,118) else
    if 440*h ≤ 116*a then (1581,116) else
    if 350*h ≤ 113*a then (1530,113) else (1459,108)
  ⟨h,r,m,a,up (3236*h-dp.2*a) dp.1⟩

def broad (h a b : ℕ) : Prop :=
    (280*h ≤ 108*a ∧ 3236*h ≤ 108*a+1459*b) ∨
    (350*h ≤ 113*a ∧ 3236*h ≤ 113*a+1530*b) ∨
    (440*h ≤ 116*a ∧ 3236*h ≤ 116*a+1581*b) ∨
    (500*h ≤ 118*a ∧ 3236*h ≤ 118*a+1596*b) ∨
    (550*h ≤ 119*a ∧ 3236*h ≤ 119*a+1600*b)

instance (h a b : ℕ) : Decidable (broad h a b) := by unfold broad; infer_instance

def good (p : Row) (w : Quote) : Prop :=
  115 ≤ left p ∧ left p + 1 = p.iy ∧ 25*(right p+p.iz+left p) = p.hi ∧
  25*p.iz + 50*p.iy ≤ p.hi ∧
  32000000 ≤ left p*w.h ∧ 1000000*right p ≤ left p*w.r ∧
  w.r ≤ 1700000 ∧ w.r^3+1545177448000000000 ≤ 12000000000000*w.m ∧
  455000 ≤ w.m ∧ 133000000*w.m+166*w.h^2 ≤ 100000000*w.a ∧ broad w.h w.a w.b

instance (p : Row) (w : Quote) : Decidable (good p w) := by unfold good; infer_instance

def rows := SignedReflection.Packets.Short.table

theorem checked : rows.length = 195 ∧
    rows.all (fun p => decide (good p (quote p))) = true := by decide +kernel

def Matches (c : Cell) (p : Row) :=
  c.h = 1/16 ∧ c.b = (p.hi:ℝ)/400 ∧ c.Y = (p.iy:ℝ)/16 ∧ c.Z = (p.iz:ℝ)/16

theorem choose {h a b : ℕ} {x : ℝ} (hh : broad h a b) (hx : x ≤ (h:ℝ)/1000000) :
    ∃ L R c, Shape L R x ((a:ℝ)/1000000) c ((b:ℝ)/1000000) := by
  rcases hh with hh|hh|hh|hh|hh
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨20.7,2.8,1.08*((a:ℝ)/1000000),?_⟩
    exact Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨23.7,3.5,1.13*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩)
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨27.5,4.4,1.16*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩))
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨29.9,5,1.18*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩)))
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨32,5.5,1.19*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,by linarith,by linarith⟩))))

end SpectralChen.Intervals.Rows.Ordered.Micro
