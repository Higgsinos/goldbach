import Second.Frames.HalfRectangles
import Chen.Estimates.Common.ReciprocalShift

/-! Principal masses and short-variable spacing on the half-line.
The principal bound for the asymmetric frame estimates its one high
prime with the integrated polynomial Mangoldt moment. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 3000000
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SignedReflection.Targets
open SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main

theorem halfF_mass (g : GRH) (N : ℕ) (hL : 4600 ≤ log N) :
    (∑ i ∈ (halfF N hL).sample, (halfF N hL).density N i) ≤ ((N:ℝ)/6)*0.2814 := by
  have h := infinite_main g hL
  unfold halfF
  simpa [AsymFrame.shortLong_sample, AsymFrame.shortLong_density, L] using h

theorem reciprocal_upper (g : GRH) {u v : ℝ} (hu : 200 ≤ u) (huv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u)+1/10^24 := by
  have hh := t2_shift g hu huv s hs
  refine (sum_le_sum (fun p hp => ?_)).trans hh
  have h : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem halfG_short_recip (g : GRH) (N : ℕ) (hL : 4600 ≤ log N) :
    (∑ q ∈ (halfG N hL).short, 1/(q:ℝ)) ≤ 0.694 := by
  let L := log N
  have hh := reciprocal_upper g (u := L/6) (v := L/3) (by dsimp [L]; linarith)
    (by dsimp [L]; linarith) (halfG N hL).short (fun p hp => by
      obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hp
      exact ⟨h2,h3.le,(Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp h1))).trans
          (Nat.floor_le (exp_pos _).le)⟩)
  have hratio : (L/3)/(L/6)=2 := by
    have h : L ≠ 0 := by dsimp [L]; linarith
    field_simp
    norm_num
  rw [hratio] at hh
  linarith [Real.log_two_lt_d9]

theorem halfG_middle_recip (g : GRH) (N : ℕ) (hL : 4600 ≤ log N) :
    (∑ q ∈ (halfG N hL).long₁, 1/(q:ℝ)) ≤ 0.696 := by
  let L := log N
  have hh := reciprocal_upper g (u := L/6-1) (v := L/3+1) (by dsimp [L]; linarith)
    (by dsimp [L]; linarith) (halfG N hL).long₁ (fun p hp => by
      obtain ⟨_,hpr,hlo,hhi⟩ := mem_filter.mp hp
      have hp' : (0:ℝ)<p := by exact_mod_cast hpr.pos
      have hl : exp (L/6-1) ≤ p := (lt_log_iff_exp_lt hp').mp hlo |>.le
      have hu : (p:ℝ) ≤ exp (L/3+1) := by
        apply (log_le_iff_le_exp hp').mp
        change log p < (middleCell L hL).U + (middleCell L hL).h at hhi
        unfold U middleCell at hhi
        linarith
      exact ⟨hpr,hl,hu⟩)
  have hratio : (L/3+1)/(L/6-1) ≤ 2.004 := by
    rw [div_le_iff₀ (by dsimp [L]; linarith)]
    dsimp [L]; linarith
  have hlog := log_le_log (show 0<(L/3+1)/(L/6-1) from div_pos
    (by dsimp [L]; linarith) (by dsimp [L]; linarith)) hratio
  rw [show (2.004:ℝ)=2*1.002 by norm_num, log_mul (by norm_num) (by norm_num)] at hlog
  linarith [Real.log_two_lt_d9,log_le_sub_one_of_pos (show (0:ℝ)<1.002 by norm_num)]

theorem halfG_inner (g : GRH) (N : ℕ) (hL : 4600 ≤ log N)
    (hN : 0 < N) {q r : ℕ} (hq : q ∈ (halfG N hL).short) (hr : r ∈ (halfG N hL).long₁) :
    (∑ s ∈ (halfG N hL).long₂, (halfG N hL).g₁ r * (halfG N hL).g₂ s *
      (halfG N hL).kernel.W ((q:ℝ)*r*s/N)) ≤
        (1.00052/6 * scale N q r)/(log N/3-1) := by
  let f := halfG N hL
  let X := scale N q r
  let A := log N/3-1
  have hq' := (halfG_primes N hL).1 q hq
  have hr' := (halfG_primes N hL).2.1 r hr
  have hX := scale_pos hN hq' hr'
  have hA : 400 ≤ A := by dsimp [A]; linarith
  have hlo (s : ℕ) (hs : s ∈ f.long₂) : exp A < (s:ℝ) := (highCell (log N) hL).long_gt hs
  have hrow (s : ℕ) (hs : s ∈ f.long₂) :
      f.g₁ r*f.g₂ s*f.kernel.W ((q:ℝ)*r*s/N) ≤ test X s/A := by
    let x := (q:ℝ)*r*s/N
    have h1 : 0≤ f.g₁ r ∧ f.g₁ r≤1 := (middleCell (log N) hL).G_bounds _
    have h2 : 0≤ f.g₂ s ∧ f.g₂ s≤1 := (highCell (log N) hL).G_bounds _
    have hW := f.kernel.W_bounds x
    have hh : f.g₁ r * f.g₂ s * f.kernel.W x ≤ w x :=
      (mul_le_of_le_one_left hW.1 ((mul_le_of_le_one_right h1.1 h2.2).trans h1.2)).trans hW.2
    refine hh.trans ?_
    have hs' := (halfG_primes N hL).2.2 s hs
    have hx : 0≤x := by unfold x; positivity
    have he : (s:ℝ)/X=x := scale_eq hN hq' hr' s
    have hlog := (lt_log_iff_exp_lt (by exact_mod_cast hs'.pos : (0:ℝ)<s)).mpr (hlo s hs)
    unfold w
    by_cases hxx : x ≤ 1
    · rw [ite_eq_left ⟨hx,hxx⟩,test_formula hX hs' ((div_le_one hX).mp (he.symm ▸ hxx)),he]
      have hp : 0≤x*(1-x) := by positivity
      have ha : (A:ℝ)>0 := by linarith
      apply (le_div_iff₀ ha).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxx) (by norm_num : (0:ℝ)≤1/6000),
        mul_le_mul_of_nonneg_right hlog.le hp,
        mul_nonneg (log_natCast_nonneg s) (mul_nonneg (by norm_num : (0:ℝ)≤1/6000) (sub_nonneg.mpr hxx))]
    · rw [ite_eq_right (not_and.mpr (fun _ => hxx))]
      exact div_nonneg (test_nonneg X s) (by linarith)
  refine (sum_le_sum hrow).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (test_sum g hA hX f.long₂ hlo) (by linarith)

theorem halfG_mass (g : GRH) (N : ℕ) (hL : 4600 ≤ log N) (hN : 0 < N) :
    (∑ i ∈ (halfG N hL).sample, (halfG N hL).density N i) ≤ ((N:ℝ)/6)*0.245 := by
  let L := log N
  let f := halfG N hL
  let A := L/3-1
  have hA : 0 < A := by dsimp [A,L]; linarith
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL' : 0≤L := by dsimp [L]; linarith
  change (∑ i ∈ f.sample, f.density N i) ≤ _
  have heq : (∑ i ∈ f.sample, f.density N i) =
      L/6 * ∑ q ∈ f.short, ∑ r ∈ f.long₁, ∑ s ∈ f.long₂,
        f.g₁ r * f.g₂ s * f.kernel.W ((q:ℝ)*r*s/N) := by
    unfold AsymFrame.sample
    simp only [sum_product, mul_sum]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro s hs
    have hconst : f.a*f.kernel.b = L/6 := by unfold f halfG L infinite; ring
    unfold AsymFrame.density
    rw [hconst]
    simp only [prod, Nat.cast_mul]
    ring
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun q hq =>
    sum_le_sum (fun r hr => halfG_inner g N hL hN hq hr))) (by positivity : 0≤L/6)).trans ?_
  have hsum : (∑ q∈f.short, ∑ r∈f.long₁, (1.00052/6*scale N q r)/A) =
      (1.00052/6*(N:ℝ)/A)*(∑ q∈f.short, 1/(q:ℝ))*(∑ r∈f.long₁, 1/(r:ℝ)) := by
    rw [mul_assoc, mul_sum]
    simp_rw [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro r hr
    unfold scale
    ring
  rw [hsum]
  have hq : 0≤∑ q∈f.short, 1/(q:ℝ) := sum_nonneg fun _ _ => by positivity
  have hr : 0≤∑ r∈f.long₁, 1/(r:ℝ) := sum_nonneg fun _ _ => by positivity
  have hq' := halfG_short_recip g N hL
  have hr' := halfG_middle_recip g N hL
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hq'
    (by positivity : 0≤1.00052/6*(N:ℝ)/A)) hr' hr (by positivity)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0≤L/6)).trans ?_
  have hratio : L/A ≤ 3.003 := by rw [div_le_iff₀ hA]; dsimp [L,A]; linarith
  have he : L/6*(1.00052/6*(N:ℝ)/A*0.694*0.696) =
      ((N:ℝ)/6)*(L/A)*(1.00052/6*0.694*0.696) := by ring
  rw [he]
  calc
    _ ≤ ((N:ℝ)/6)*3.003*(1.00052/6*0.694*0.696) := by gcongr
    _ = ((N:ℝ)/6)*(3.003*(1.00052/6*0.694*0.696)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

end
end Second.Frames



