import SpectralChen.BoxPrime

/-!
# Both kinds of boxes on the high conductors
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed SpectralChen.Matrix
open scoped Classical

variable {N h r m n : ℕ} {Z W δ B : ℝ} {f : ℕ → ℝ}

def sample (N h : ℕ) (f : ℕ → ℝ) : Spectrum :=
  window (N*h) ((N-1)/4) (3*N/4) f

theorem sample_eq (hN : 0 < N) (h : ℕ) (f : ℕ → ℝ) (χ : DirichletCharacter ℂ r) :
    sample N h f r χ = ∑ i ∈ center N with i.Coprime h, (f i:ℂ) * χ i := by
  rw [sample,window_eq,interval_center hN,filter_filter]
  simp [Nat.coprime_mul_iff_right,interval]

theorem sample_congr (hN : 0 < N) (h : ℕ) {f g : ℕ → ℝ}
    (he : ∀ m ∈ center N, f m = g m) :
    sample N h f = sample N h g := by
  funext r χ
  rw [sample_eq hN,sample_eq hN]
  exact sum_congr rfl fun i hi => by rw [he i (mem_filter.mp hi).1]

theorem rectangle_conv (x y : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) :
    rectangle x y a i = convolve (single x y) a i := by
  have he : (Ioc x y).filter (fun p => p.Prime ∧ p ∣ i) =
      i.divisors.filter (fun p => p ∈ Ioc x y ∧ p.Prime) := by
    ext p; simp [Nat.mem_divisors,hi]; tauto
  rw [rectangle,he,convolve,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold single
  split <;> simp

theorem sample_single (N h x y : ℕ) :
    sample N h (single x y) =
    window (N*h) (max ((N-1)/4) x) (min (3*N/4) y) primeOne := by
  funext r χ
  have he : Ioc (max ((N-1)/4) x) (min (3*N/4) y) =
      (Ioc ((N-1)/4) (3*N/4)).filter (fun i => i ∈ Ioc x y) := by
    ext i; simp only [mem_filter,mem_Ioc]; omega
  rw [sample,window,window,twisted,twisted,he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Ioc x y <;> simp [hi,single,coeff,primeOne]

theorem cut_le_left (p : Frame N Z W) : cut Z ≤ (N-1)/4 := by
  have hz := p.zpos
  have h₁ : (cut Z:ℝ) ≤ W :=
    (Nat.floor_le (by positivity : 0 ≤ Z^80)).trans
      ((pow_le_pow_right₀ p.zone (by decide : 80 ≤ 500)).trans p.hw)
  have h₂ : W^2 ≤ N := (pow_le_pow_right₀ p.wone (by decide : 2 ≤ 2000)).trans p.room
  have h₃ : 1000 ≤ W := p.hz.trans p.zw
  have h₄ : 4*(cut Z:ℝ)+1 ≤ N := by nlinarith only [h₁,h₂,h₃]
  norm_cast at h₄
  omega

theorem sample_high {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hf : IsBox N δ B f) (hb : B ≤ Z) (hd : Z^80 ≤ (N:ℝ)^δ) :
    blockCost T h (sample N h f) ≤ 16*cap N h Z := by
  have hz := p.zpos
  have hc : 0 ≤ cap N h Z := by unfold cap; positivity
  rcases hf.shape with ⟨x,y,_,_,he⟩|⟨x,y,a,_,_,hx,ha,he⟩
  · rw [sample_congr p.npos h he,sample_single]
    rcases le_total (max ((N-1)/4) x) (min (3*N/4) y) with hu|hu
    · exact prime_cost p ht hh ((cut_le_left p).trans (le_max_left _ _)) hu (by omega)
    · have hh' : window (N*h) (max ((N-1)/4) x) (min (3*N/4) y) primeOne = 0 := by
        funext r χ; simp [window,twisted,Ioc_eq_empty_of_le hu]
      rw [hh',cost_zero]
      positivity
  · have he' : ∀ i ∈ center N, f i = convolve (single x y) a i := fun i hi =>
      (he _ hi).trans (rectangle_conv x y a (center_nonzero hi))
    rw [sample_congr p.npos h he', sample]
    refine le_trans (balanced_cost p (ht.high p) (mem_Icc.mp hh).1 _ _ _
      (by omega) (by omega) ?_ ?_ ?_ ?_) (by linarith only [hc])
    · intro i _ hi
      have h₁ : x < i := (mem_Ioc.mp (of_not_not (fun h => hi
        (by simp [single,h])) : i ∈ Ioc x y)).1
      exact hd.trans (hx.trans (by exact_mod_cast h₁))
    · intro i _
      unfold single
      split <;> simp [p.zone,hz.le]
    · exact fun i hi hv => hd.trans ((ha i hi).2 hv)
    · intro K hk
      refine (sum_le_sum (g:=fun _ => Z^2) ?_).trans_eq (by simp)
      intro i hi
      have hm := mem_Icc.mp hi
      exact pow_le_pow_left₀ (norm_nonneg _) ((coeff_bound _ _ _).trans
        ((ha i (mem_Icc.mpr ⟨hm.1,hm.2.trans hk⟩)).1.trans hb)) 2

end SpectralChen.Boxes