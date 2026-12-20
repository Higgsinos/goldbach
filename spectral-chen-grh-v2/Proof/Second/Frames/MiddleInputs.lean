import Second.Frames.MiddleConstants
import SpectralChen.Reflection.GlobalOrderedLowerPacket
import SpectralChen.Reflection.GlobalOrderedMiddlePrice
import SpectralChen.Reflection.GlobalOrderedShort

/-! The primitive long-window and short spacing constants for all three
middle bands are read independently from the verified spectral inputs. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SignedReflection.Targets

theorem shell_constants_checked : Shell.current.all (fun p=>
    decide ((Lower.quote p).a+(Lower.quote p).b≤984000) &&
      Shell.fees.any (fun f=>decide (Shell.fits p f ∧ f.d≤220000000)))=true := by decide +kernel

theorem widen_T5 (c : Cell) {d : ℕ} {J B K : ℝ} (hJ : J≤ K) (ht : c.T5 d J B) : c.T5 d K B := by
  intro τ f hf χ hχ
  have hpos : (0:ℝ)< f := by exact_mod_cast Nat.pos_of_mem_divisors (mem_erase.mp hf).2
  have hlog : 0≤ log ((f:ℝ)*(4+|τ|)) := log_nonneg (by
    have h1 : (1:ℝ)≤ f := by exact_mod_cast Nat.pos_of_mem_divisors (mem_erase.mp hf).2
    nlinarith only [h1,abs_nonneg τ,mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg τ)])
  exact (ht τ f hf χ hχ).trans (add_le_add_left (mul_le_mul_of_nonneg_right hJ hlog) B)

theorem middle_low_input (c : Cell) (g : GRH) {p : Lower.Row} (hp : p∈Shell.current) (hm : Lower.Matches c p) :
    (∀ m,c.T5 m MiddleConstants.low.J MiddleConstants.low.B) ∧
      ∀ N : ℕ,spacing (c.short N) c.Q≤ MiddleConstants.low.beta*exp (c.b-2*c.Y) := by
  have hc := List.all_eq_true.mp shell_constants_checked p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨hJ,f,hf,hfit,hfee⟩:=hc
  have hJ' : Lower.J (Lower.quote p)≤ MiddleConstants.low.J := by
    unfold Lower.J MiddleConstants.low
    have hh : ((Lower.quote p).a:ℝ)+(Lower.quote p).b≤984000 := by exact_mod_cast hJ
    linarith
  constructor
  · intro m
    exact widen_T5 c hJ' (Shell.T5 g hp hm m)
  · intro N
    have h :=(Shell.T9 g hf hfit hm N).2
    have hh : (f.d:ℝ)/10^9≤ MiddleConstants.low.beta := by
      unfold MiddleConstants.low
      have h' : (f.d:ℝ)≤220000000 := by exact_mod_cast hfee
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le)

theorem middle_second_input (c : Cell) (g : GRH) (hh : c.h=1/64) (hu : c.Y≤ c.U) (hv : 24≤ c.hi)
    (hZ : 4.875≤ c.Z) (hw : 16.375≤ c.b-2*c.Y)
    (hshape : (19.79≤ c.lo ∧ c.hi≤1.599*c.lo)∨(21.92≤ c.lo ∧ c.hi≤1.597*c.lo)) :
    (∀ m,c.T5 m MiddleConstants.middle.J MiddleConstants.middle.B) ∧
      ∀ N : ℕ,spacing (c.short N) c.Q≤ MiddleConstants.middle.beta*exp (c.b-2*c.Y) := by
  constructor
  · intro m
    rcases hshape with h|h
    · exact c.T5_S06 g hh h.1 hu hv h.2 m
    · exact widen_T5 c (show (0.4515:ℝ)≤ MiddleConstants.middle.J by norm_num [MiddleConstants.middle]) (c.T5_S07 g hh h.1 hu hv h.2 m)
  · intro N
    exact c.spacing_S06 g hw hZ N

theorem middle_high_input (c : Cell) (g : GRH) (hh : c.h=1/64) (hu : c.Y≤ c.U) (hv : 24≤ c.hi)
    (hZ : 6.25≤ c.Z) (hw : 20.375≤ c.b-2*c.Y) (hlo : 23.4≤ c.lo) (hhi : c.hi≤1.605*c.lo) :
    (∀ m,c.T5 m MiddleConstants.high.J MiddleConstants.high.B) ∧
      ∀ N : ℕ,spacing (c.short N) c.Q≤ MiddleConstants.high.beta*exp (c.b-2*c.Y) := by
  exact ⟨fun m=>c.T5_S08 g hh hlo hu hv hhi m,fun N=>c.spacing_S08 g hw hZ N⟩

end
end Second.Frames

