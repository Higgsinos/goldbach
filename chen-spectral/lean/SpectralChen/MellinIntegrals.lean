import SpectralChen.MellinProfiles
import SpectralChen.MellinMean
import SpectralChen.MellinForced

/-! # Contour integrals of the four arithmetic kernels -/
noncomputable section
namespace SpectralChen.Mellin

def I₁ (f g : ℝ → ℂ) (N : ℕ) :=
  contour (fun s => contour (fun t => f s*g t*K₁ N (shift N s) (shift N t)))

def I₀ (f g : ℝ → ℂ) (N : ℕ) :=
  contour (fun s => contour (fun t => f s*g t*K₀ N (shift N s) (shift N t)))

def IStar (f g : ℝ → ℂ) (N r : ℕ) :=
  contour (fun s => contour (fun t => f s*g t*KStar N r (shift N s) (shift N t)))

def I₂ (f g u v : ℝ → ℂ) (N : ℕ) :=
  contour (fun s => contour (fun t => contour (fun a => contour (fun b =>
    f s*g t*(u a*v b)*K₂ N (shift N s) (shift N t) (shift N a) (shift N b)))))

theorem phase_norm {p : ℕ} (hp : 0 < p) (u : ℂ) :
    ‖phase p u‖ = (p:ℝ)^(-u.re) := by
  rw [phase_eq hp,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast hp),Complex.neg_re]

theorem shift_re (N : ℕ) (s : ℝ) : (shift N s).re = 1/Real.log N := by
  rw [shift,Complex.div_ofReal_re,line_re]

theorem shift_phase_norm (N : ℕ) {p : ℕ} (hp : 0 < p) (s : ℝ) :
    ‖phase p (shift N s)‖ = (p:ℝ)^(-(1/Real.log N)) := by
  rw [phase_norm hp,shift_re]

end SpectralChen.Mellin
