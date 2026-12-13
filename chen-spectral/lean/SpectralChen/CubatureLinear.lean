import SpectralChen.CubatureFormEval
import SpectralChen.CubatureDual

/-!
# Affinity of the actual three-mark waves on the ten-grid
-/

noncomputable section
namespace SpectralChen.Endpoint.Upper
open Cubature Shape

def Lin.aligned (p : Lin) :=
  ∃ n : ℤ, (n ≤ p.x ∧ p.x ≤ n+1) ∧ (n ≤ p.y ∧ p.y ≤ n+1) ∧ (n ≤ p.z ∧ p.z ≤ n+1)

def Lin.clip (p : Lin) (t : ℤ) : Lin := ⟨max (t-p.x) 0,max (t-p.y) 0,max (t-p.z) 0⟩

def Lin.complement (p : Lin) : Lin := ⟨10-p.x,10-p.y,10-p.z⟩

def Lin.reading (p : Lin) (t : ℤ) : Lin := ⟨ramp t p.x,ramp t p.y,ramp t p.z⟩

theorem Lin.clip_eq {p : Lin} (hp : p.aligned) (t : ℤ) {l : Corner → ℝ}
    (hl : Barycentric l) :
    (p.clip t).atPoint l = Wave.ramp ((t:ℝ) - p.atPoint l) := by
  obtain ⟨n,hx,hy,hz⟩ := hp
  have he := Dual.bary_sum hl
  have ht (f : Lin) (h : f.nn) : 0 ≤ f.atPoint l := Lin.nonneg h hl
  rcases le_or_gt t n with h|h
  · have hf := ht ⟨p.x-t,p.y-t,p.z-t⟩ (by simp only [Lin.nn]; omega)
    simp only [Lin.atPoint,Int.cast_sub] at hf
    rw [Wave.ramp_neg]
    · simp [Lin.atPoint,clip,max_eq_right (by omega : t-p.x ≤ 0),
        max_eq_right (by omega : t-p.y ≤ 0),max_eq_right (by omega : t-p.z ≤ 0)]
    · unfold Lin.atPoint
      linarith only [hf,congrArg (fun x => (t:ℝ)*x) he]
  · have hf := ht ⟨t-p.x,t-p.y,t-p.z⟩ (by simp only [Lin.nn]; omega)
    simp only [Lin.atPoint,Int.cast_sub] at hf
    rw [Wave.ramp_pos]
    · simp only [Lin.atPoint,clip,max_eq_left (by omega : 0 ≤ t-p.x),
        max_eq_left (by omega : 0 ≤ t-p.y),max_eq_left (by omega : 0 ≤ t-p.z),Int.cast_sub]
      linarith only [congrArg (fun x => (t:ℝ)*x) he]
    · unfold Lin.atPoint
      linarith only [hf,congrArg (fun x => (t:ℝ)*x) he]

theorem Lin.reading_eq {p : Lin} (hp : p.aligned) (t : ℤ) {l : Corner → ℝ}
    (hl : Barycentric l) :
    (p.reading t).atPoint l = Wave.ramp ((t:ℝ) - p.atPoint l) -
      Wave.ramp ((t:ℝ) - (10-p.atPoint l)) := by
  have hc : p.complement.aligned := by
    obtain ⟨n,hx,hy,hz⟩ := hp
    exact ⟨9-n,by simp only [complement]; omega⟩
  have he : p.complement.atPoint l = 10 - p.atPoint l := by
    simp only [Lin.complement,Lin.atPoint,Int.cast_sub,Int.cast_ofNat]
    linarith only [Dual.bary_sum hl]
  rw [← Lin.clip_eq hp t hl,← he,← Lin.clip_eq hc t hl]
  simp only [Lin.atPoint,reading,ramp,clip,complement,Int.cast_sub]
  ring

def Cell.valid (c : Cell) :=
  (c.s = 1 ∧ 0 ≤ c.x ∧ 0 ≤ c.y ∧ 0 ≤ c.z ∨
    c.s = -1 ∧ 1 ≤ c.x ∧ 1 ≤ c.y ∧ 1 ≤ c.z) ∧ c.x+c.y+c.z+c.s = 10

theorem aligned {c : Cell} (hc : c.valid) :
    c.X.aligned ∧ c.Y.aligned ∧ c.Z.aligned := by
  simp only [Lin.aligned,Cell.X,Cell.Y,Cell.Z]
  rcases hc.1 with h|h
  · exact ⟨⟨c.x,by omega⟩,⟨c.y,by omega⟩,⟨c.z,by omega⟩⟩
  · exact ⟨⟨c.x-1,by omega⟩,⟨c.y-1,by omega⟩,⟨c.z-1,by omega⟩⟩

theorem linear_coords (c : Cell) {l : Corner → ℝ} (hl : Barycentric l) :
    c.X.atPoint l = c.x + c.s*l 0 ∧ c.Y.atPoint l = c.y + c.s*l 1 ∧
    c.Z.atPoint l = c.z + c.s*l 2 := by
  have he (z : ℤ) := congrArg (fun t => (z:ℝ)*t) (Dual.bary_sum hl)
  simp only [Cell.X,Cell.Y,Cell.Z,Lin.atPoint,Int.cast_add]
  exact ⟨by linarith only [he c.x],by linarith only [he c.y],by linarith only [he c.z]⟩

theorem cell_sum {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    c.X.atPoint l + c.Y.atPoint l + c.Z.atPoint l = 10 := by
  obtain ⟨hx,hy,hz⟩ := linear_coords c hl
  have he : (c.x:ℝ)+c.y+c.z+c.s = 10 := by exact_mod_cast hc.2
  linarith only [hx,hy,hz,he,congrArg (fun t => (c.s:ℝ)*t) (Dual.bary_sum hl)]

def Cell.parts (c : Cell) (l : Corner → ℝ) :=
  [c.X.atPoint l/10,c.Y.atPoint l/10,c.Z.atPoint l/10]

theorem signal_eq {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    {t : ℤ} (ht : 0 ≤ t) (hu : t ≤ 10) :
    Wave.X (c.parts l) ((t:ℝ)/10) = (c.signal t).atPoint l / 10 := by
  have he : (c.signal t).atPoint l = (t:ℝ) - (c.X.reading t).atPoint l -
      (c.Y.reading t).atPoint l - (c.Z.reading t).atPoint l := by
    simp only [Cell.signal,Lin.atPoint,read,Cell.X,Cell.Y,Cell.Z,Lin.reading,Int.cast_sub]
    linarith only [congrArg (fun y => (t:ℝ)*y) (Dual.bary_sum hl)]
  obtain ⟨hx,hy,hz⟩ := aligned hc
  have hs : c.X.atPoint l/10 + c.Y.atPoint l/10 + c.Z.atPoint l/10 = 1 := by
    linarith only [cell_sum hc hl]
  have hr (u : ℝ) : Wave.ramp ((t:ℝ)/10-u/10) =
      Wave.ramp ((t:ℝ)-u)/10 := by
    rw [show (t:ℝ)/10-u/10 = (1/10)*((t:ℝ)-u) by ring,Dual.ramp_scale (by norm_num)]
    ring
  have hr' (u : ℝ) : Wave.ramp ((t:ℝ)/10-(1-u/10)) =
      Wave.ramp ((t:ℝ)-(10-u))/10 := by
    rw [show (1:ℝ)-u/10 = (10-u)/10 by ring,hr]
  have h₁ : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₂ : (t:ℝ) ≤ 10 := by exact_mod_cast hu
  rw [Wave.X,Cell.parts,Dual.diff_three _ hs,he,Lin.reading_eq hx _ hl,Lin.reading_eq hy _ hl,
    Lin.reading_eq hz _ hl,Wave.ramp_pos (by positivity : 0 ≤ (t:ℝ)/10),
    Wave.ramp_neg (by linarith : (t:ℝ)/10-1 ≤ 0)]
  simp only [hr',hr]
  ring

end SpectralChen.Endpoint.Upper
