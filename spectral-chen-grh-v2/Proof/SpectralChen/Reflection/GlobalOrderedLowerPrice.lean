import SpectralChen.Reflection.GlobalOrderedLower
import SpectralChen.Reflection.GlobalOrderedMiddlePrice
import Chen.Estimates.Common.PacketGrid
/-! Integer arithmetic for the two packet grids with long windows above 15.2. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

abbrev Row := SignedReflection.Packets.Cell

structure Quote where
  h : ℕ
  r : ℕ
  m : ℕ
  a : ℕ
  b : ℕ

def up (a b : ℕ) := (a+b-1)/b

def quote (p : Row) : Quote :=
  let h := up 128000000 (4*p.iy-1)
  let r := up (1000000*(4*p.hi+25-100*p.iy-100*p.iz)) (100*p.iy-25)
  let m := up (r^3+1545177448000000000) 12000000000000
  let a := up (140000000*m+175*h^2) 100000000
  let d := if 8370*h ≤ 1327*a then 53880 else
    if 7740*h ≤ 1327*a then 52590 else
    if 7140*h ≤ 1327*a then 51200 else
    if 6650*h ≤ 1327*a then 49960 else 48390
  ⟨h,r,m,a,up (128170*h-1327*a) d⟩

def broad (h a b : ℕ) : Prop :=
    (6070*h ≤ 1327*a ∧ 128170*h ≤ 1327*a+48390*b) ∨
    (6650*h ≤ 1327*a ∧ 128170*h ≤ 1327*a+49960*b) ∨
    (7140*h ≤ 1327*a ∧ 128170*h ≤ 1327*a+51200*b) ∨
    (7740*h ≤ 1327*a ∧ 128170*h ≤ 1327*a+52590*b) ∨
    (8370*h ≤ 1327*a ∧ 128170*h ≤ 1327*a+53880*b)

instance (h a b : ℕ) : Decidable (broad h a b) := by unfold broad; infer_instance

def good (p : Row) (w : Quote) : Prop :=
  244 ≤ p.iy ∧ 25*p.iz + 50*p.iy ≤ p.hi ∧ 36800+100*p.iz+100*p.iy ≤ 4*p.hi+25 ∧
  128000000+w.h ≤ 4*p.iy*w.h ∧
  1000000*(4*p.hi+25)+25*w.r ≤ 100000000*(p.iy+p.iz)+100*p.iy*w.r ∧
  w.r ≤ 1580000 ∧ w.r^3+1545177448000000000 ≤ 12000000000000*w.m ∧
  410000 ≤ w.m ∧ 140000000*w.m+175*w.h^2 ≤ 100000000*w.a ∧
  w.b ≤ 340000 ∧ w.a ≤ 660000 ∧ broad w.h w.a w.b

instance (p : Row) (w : Quote) : Decidable (good p w) := by unfold good; infer_instance

def rows := SignedReflection.Packets.table ++ SignedReflection.Packets.Outer.table

theorem checked : rows.length = 146 ∧
    rows.all (fun p => decide (good p (quote p))) = true := by decide +kernel

def Matches (c : Cell) (p : Row) :=
  c.h = 1/64 ∧ c.b = (p.hi:ℝ)/400 ∧ c.Y = (p.iy:ℝ)/16 ∧ c.Z = (p.iz:ℝ)/16

def J (w : Quote) := ((w.a:ℝ)+w.b)/2000000

theorem choose {h a b : ℕ} {x : ℝ} (hh : broad h a b) (hx : x ≤ (h:ℝ)/1000000) :
    ∃ L, Shape L x (1.327*((a:ℝ)/1000000)) ((b:ℝ)/1000000) := by
  rcases hh with hh|hh|hh|hh|hh
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    exact ⟨58.5,Or.inl ⟨rfl,by linarith,by linarith⟩⟩
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    exact ⟨61.5,Or.inr (Or.inl ⟨rfl,by linarith,by linarith⟩)⟩
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    exact ⟨64,Or.inr (Or.inr (Or.inl ⟨rfl,by linarith,by linarith⟩))⟩
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    exact ⟨67,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by linarith,by linarith⟩)))⟩
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    exact ⟨70,Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,by linarith,by linarith⟩))))⟩

end SpectralChen.Intervals.Rows.Ordered.Lower
