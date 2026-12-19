import Chen.Estimates.Middle.ReciprocalTinyBands
import Chen.Estimates.Middle.ReciprocalTinyTail
import Chen.Estimates.Middle.ReciprocalSmallScale

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered Targets Finset
open SignedReflection.Reciprocal.Small (bill bins bins_ok)
open SpectralChen.Resolvent.Finite (lower prec)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {h z y N : ℕ} {d : Cell}

def early (s : Finset ℕ) := s.filter (fun p : ℕ => (p:ℝ) ≤ exp 9.875)
def late (s : Finset ℕ) := s.filter (fun p : ℕ => ¬ (p:ℝ) ≤ exp 9.875)
def kernelAt (h y i : ℕ) := kern (A y) (C h y - 320*i) 10240
def tinyS (h z y : ℕ) := bill z (fun _ => D) 128 bins + (up D 500 + logval 1264 (W h y))
def tinyθ (h z y : ℕ) := bill z (kernelAt h y) 128 bins + priceθ h 1264 y 20000000
def tinyM (h z y : ℕ) :=
  up ((10*h-896)*tinyθ h z y) 5120 +
  up (3*h*132*142*tinyS h z y*prec) (2*10000*(y-2)*lower (y-2) 256)

structure Tiny (h z y : ℕ)  : Prop extends Core h z y where
  div : 4 ∣ z
  mark : z ≤ 1264
  wide : 1264+189+2*y ≤ h

namespace Tiny
variable (g : Tiny h z y) (f : Fits d h z y)
include g

lemma tail : Late h 1264 y :=
  ⟨g.hb,by decide,g.hy,g.wide,by have := g.mark;have := g.hu;omega⟩

lemma far : 9.875 ≤ edgeX h 1264 y 8 := by
  have he : edgeX h 1264 y 0 = 9.875 := by norm_num [edgeX,x,Z]
  exact he.symm.trans_le (g.tail.xedge 8)

include f
lemma extent : d.Z ≤ 9.875 ∧ 9.875 ≤ w₀ d := by
  have hz : (z:ℝ) ≤ 1264 := by exact_mod_cast g.mark
  rw [f.hz,←g.toCore.upper_eq f]
  exact ⟨by linarith,g.far.trans g.tail.xlast⟩

lemma binK (j : ℕ) (hj : z ≤ 4*j) (hj' : j < 316) (t : ℝ)
    (ht : (j:ℝ)/32 ≤ t) (ht' : t ≤ 9.875) :
    envelope d (radius y) t ≤ (kernelAt h y j:ℝ)/D := by
  have hm := env_anti d (g.toCore.r_eq f) g.toCore.radius_pos (g.toCore.top f)
  have h₁ : d.Z ≤ (j:ℝ)/32 := by
    rw [f.hz]
    linarith only [show (z:ℝ) ≤ 4*j by exact_mod_cast hj]
  have h₂ := ht'.trans (g.extent f).2
  apply (hm ⟨h₁,ht.trans h₂⟩ ⟨h₁.trans ht,h₂⟩ ht).trans
  rw [←g.toCore.env_eq f,g.tail.first_line (ht.trans (ht'.trans g.far)),radius]
  have h₃ : 320*j ≤ C h y := by
    have hh := g.tail.raw.2.2.2.2.2.1
    unfold Z at hh
    omega
  have hh := kern_bound g.toCore.raw.1 (show 0 < 10240 by norm_num) (C h y-320*j)
  rw [Nat.cast_sub h₃,Nat.cast_mul] at hh
  push_cast at hh
  exact le_trans (le_of_eq (by congr 1;ring)) hh

lemma early_bound (F : ℝ → ℝ) (u : ℕ → ℕ)
    (hu : ∀ j, z ≤ 4*j → j < 316 → ∀ t : ℝ, (j:ℝ)/32 ≤ t → t ≤ 9.875 → F t ≤ (u j:ℝ)/D) :
    (∑ q ∈ early (d.short N), F (log q)/q) ≤ (bill z u 128 bins:ℝ)/D := by
  apply bins_ok.bound u F g.div hu
  intro q hq
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  obtain ⟨hp,hz,-⟩ := short_log d hq
  rw [f.hz] at hz
  have h₁ : (512:ℝ) ≤ z := by exact_mod_cast g.hz
  exact ⟨hp,hz,(exp_le_exp.mpr (by push_cast;linarith)).trans_lt hz,h⟩

end Tiny
end SignedReflection.Reciprocal.Window.Fast
