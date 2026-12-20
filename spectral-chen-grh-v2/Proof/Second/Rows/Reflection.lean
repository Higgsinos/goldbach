import Second.Rows.Ordered
import Second.Rows.Majorant
import Second.Rows.Marks
import Second.Frames.Ordered

/-! The qHH charge on actual prime rows is carried into the smoothed
ordered reflection measure with its exact two (or six) orders. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

namespace Reflection
abbrev Frame := SpectralChen.Intervals.Rows.Ordered.Cell
abbrev Triple := SpectralChen.Intervals.Rows.Ordered.Cell.Triple

variable {N : ℕ}

/-- A positive true-row mass can be transported into a common ordered
sample by the injective change of reflected index t ↦ N−t. -/
theorem transport {ι : Type*} [DecidableEq ι] (S : Finset ℕ)
    (T : ℕ → Finset ι) (R : Finset ι) (p : ι → ℕ) (a : ι → ℝ)
    (hS : ∀ t ∈ S, t < N)
    (ha : ∀ i ∈ R, 0 ≤ a i)
    (hT : ∀ t ∈ S, T t ⊆ R.filter fun i => p i = N-t) :
    ∑ t ∈ S, ∑ i ∈ T t, a i ≤ ∑ i ∈ R, a i := by
  let R0 := R.filter fun i => p i ∈ S.image fun t => N-t
  have hi : ∀ i ∈ R0, p i ∈ S.image (fun t => N-t) := fun i hi => (mem_filter.mp hi).2
  calc
    _ ≤ ∑ t ∈ S, ∑ i ∈ R.filter (fun i => p i = N-t), a i := by
      refine sum_le_sum fun t ht => sum_le_sum_of_subset_of_nonneg (hT t ht) ?_
      intro i hi _
      exact ha i (mem_filter.mp hi).1
    _ = ∑ u ∈ S.image (fun t => N-t), ∑ i ∈ R.filter (fun i => p i = u), a i := by
      symm
      apply sum_image
      intro t ht u hu he
      have h1 := hS t ht
      have h2 := hS u hu
      change N-t = N-u at he
      omega
    _ = ∑ i ∈ R0, a i := by
      rw [← sum_fiberwise_of_maps_to hi]
      apply sum_congr rfl
      intro u hu
      congr 1
      ext i
      simp only [R0,mem_filter]
      constructor
      · rintro ⟨hi,he⟩
        exact ⟨⟨hi,he.symm ▸ hu⟩,he⟩
      · rintro ⟨⟨hi,_⟩,he⟩
        exact ⟨hi,he⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => ha i hi)

theorem f_cover (c : Cell N) (f : Frame) (hZ : f.Z = c.Z) (hY : f.Y = c.Y)
    (hb : f.b = c.b) {t : ℕ} (ht : t ∈ sample N) {i : Triple}
    (hi : i ∈ orderedF (N-t) c.Z c.Y) :
    i ∈ f.sample N ∧ SpectralChen.Intervals.Rows.Ordered.Cell.prod i = N-t ∧
      f.G (Real.log i.2.1) = 1 ∧ f.G (Real.log i.2.2) = 1 := by
  obtain ⟨hm,hqr,hqs,hp⟩ := mem_filter.mp hi
  obtain ⟨hq,hrs⟩ := mem_product.mp hm
  obtain ⟨hr,hs,hne⟩ := mem_offDiag.mp hrs
  obtain ⟨hq',hqZ⟩ := mem_filter.mp hq
  obtain ⟨hr',hrY⟩ := mem_filter.mp hr
  obtain ⟨hs',hsY⟩ := mem_filter.mp hs
  have hqP := Nat.prime_of_mem_primeFactors hq'
  have hrP := Nat.prime_of_mem_primeFactors hr'
  have hsP := Nat.prime_of_mem_primeFactors hs'
  have hqA := (mem_filter.mp (factors_mem_active ht hq' hqZ)).2.2.1
  have hprod := c.row_log ht
  have hq0 : (i.1:ℝ) ≠ 0 := by exact_mod_cast hqP.ne_zero
  have hr0 : (i.2.1:ℝ) ≠ 0 := by exact_mod_cast hrP.ne_zero
  have hs0 : (i.2.2:ℝ) ≠ 0 := by exact_mod_cast hsP.ne_zero
  rw [← hp,Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero hq0 hr0) hs0,
    Real.log_mul hq0 hr0] at hprod
  have hqu : Real.log i.1 ≤ f.b-2*f.Y := by
    rw [hb,hY]
    linarith
  have hru : Real.log i.2.1 ≤ f.U := by
    unfold SpectralChen.Intervals.Rows.Ordered.Cell.U
    rw [hb,hZ,hY]
    linarith
  have hsu : Real.log i.2.2 ≤ f.U := by
    unfold SpectralChen.Intervals.Rows.Ordered.Cell.U
    rw [hb,hZ,hY]
    linarith
  have hq1 : f.z < i.1 := by
    unfold SpectralChen.Intervals.Rows.Ordered.Cell.z
    rw [hZ]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hqP.pos)).mp hqZ
  have hq2 : (i.1:ℝ) ≤ Real.exp (f.b-2*f.Y) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast hqP.pos)).mp hqu
  have hqshort : i.1 ∈ f.short N := by
    unfold SpectralChen.Intervals.Rows.Ordered.Cell.short SpectralChen.Intervals.Rows.Ordered.Cell.Q
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq2)),hqP,hq1,hqA⟩
  have ⟨hrlong,hgr⟩ := f.long_plateau hrP (by rw [hY]; exact hrY.le) hru
  have ⟨hslong,hgs⟩ := f.long_plateau hsP (by rw [hY]; exact hsY.le) hsu
  exact ⟨mem_product.mpr ⟨hqshort,mem_product.mpr ⟨hrlong,hslong⟩⟩,hp,hgr,hgs⟩

theorem frame_weight_eq (c : Cell N) (f : Frame) (hb : f.b = c.b)
    {t : ℕ} (ht : t ∈ sample N) {i : Triple}
    (hprod : SpectralChen.Intervals.Rows.Ordered.Cell.prod i = N-t)
    (hr : f.G (Real.log i.2.1) = 1) (hs : f.G (Real.log i.2.2) = 1) :
    f.density N i = reflectedWeight N t c.b/4 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := (mem_sample.mp ht).1; omega)
  have hlt := (mem_sample.mp ht).1
  have hq : ((N-t:ℕ):ℝ)/N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast Nat.sub_le N t)
  have hq' : 0 ≤ ((N-t:ℕ):ℝ)/N := by positivity
  unfold SpectralChen.Intervals.Rows.Ordered.Cell.density reflectedWeight
  rw [hprod,hr,hs,hb]
  unfold SpectralChen.Intervals.Rows.Ordered.Cell.W SpectralChen.Intervals.Rows.Ordered.Cell.w
    SpectralChen.Intervals.Rows.Ordered.Cell.correction W w
  rw [ite_eq_left ⟨hq',hq⟩]
  rw [hb]
  ring

theorem F₃_frame (c : Cell N) (f : Frame) (hZ : f.Z = c.Z) (hY : f.Y = c.Y)
    (hb : f.b = c.b) (U : ℕ) :
    c.F₃ ≤ (c.b*U+f.L N (Second.Frames.reflectedPrime N U))/c.Bstar := by
  let S := (sample N).filter fun t => U < t
  let R := Second.Frames.trueRows f N U
  have hN : ∀ t ∈ sample N, t < N := fun t ht => (mem_sample.mp ht).1
  have hweight (t : ℕ) (ht : t ∈ sample N) :
      0 ≤ reflectedWeight N t c.b ∧ reflectedWeight N t c.b ≤ c.b/4 := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := hN t ht; omega)
    have hq0 : 0 ≤ ((N-t:ℕ):ℝ)/N := by positivity
    have hq1 : ((N-t:ℕ):ℝ)/N ≤ 1 := (div_le_one hn).2 (by exact_mod_cast Nat.sub_le N t)
    have hw := f.W_bounds (((N-t:ℕ):ℝ)/N)
    unfold SpectralChen.Intervals.Rows.Ordered.Cell.W SpectralChen.Intervals.Rows.Ordered.Cell.w
      SpectralChen.Intervals.Rows.Ordered.Cell.correction at hw
    rw [ite_eq_left ⟨hq0,hq1⟩,hb] at hw
    have hcup : w (((N-t:ℕ):ℝ)/N) ≤ 1/4 := by unfold w; nlinarith [sq_nonneg (((N-t:ℕ):ℝ)/N-1/2)]
    have hb0 : 0 < c.b := hb ▸ f.bpos
    unfold reflectedWeight W
    exact ⟨mul_nonneg hb0.le hw.1,
      (mul_le_mul_of_nonneg_left (hw.2.trans hcup) hb0.le).trans_eq (by ring)⟩
  have horders (t : ℕ) : fOrders (N-t) c.Z c.M c.Y ≤ 6 := by
    unfold fOrders
    split_ifs <;> norm_num
  have hsmall :
      (∑ t ∈ (sample N).filter (fun t => ¬ U < t),
        reflectedWeight N t c.b/4*fOrders (N-t) c.Z c.M c.Y) ≤ c.b*U := by
    have hb0 : 0 ≤ c.b := (hb ▸ f.bpos).le
    calc
      _ ≤ ∑ t ∈ (sample N).filter (fun t => ¬ U < t), c.b := by
        refine sum_le_sum fun t ht => ?_
        have hw := hweight t (mem_filter.mp ht).1
        have ho : ((fOrders (N-t) c.Z c.M c.Y):ℝ) ≤ 6 := by exact_mod_cast horders t
        have h := mul_le_mul (show reflectedWeight N t c.b/4 ≤ c.b/16 by linarith [hw.2])
          ho (Nat.cast_nonneg _) (by positivity)
        linarith only [h,hb0]
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hsub : ((sample N).filter fun t => ¬ U < t) ⊆ Icc 1 U := by
          intro t ht
          obtain ⟨hm,hU⟩ := mem_filter.mp ht
          exact mem_Icc.mpr ⟨(mem_sample.mp hm).2.1.one_lt.le,le_of_not_gt hU⟩
        have hc : ((sample N).filter fun t => ¬ U < t).card ≤ U :=
          (card_le_card hsub).trans (by simp)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hb0
  have hlarge :
      (∑ t ∈ S, reflectedWeight N t c.b/4*fOrders (N-t) c.Z c.M c.Y) ≤
        f.L N (Second.Frames.reflectedPrime N U) := by
    have hT (t : ℕ) (ht : t ∈ S) :
        orderedF (N-t) c.Z c.Y ⊆ R.filter (fun i =>
          SpectralChen.Intervals.Rows.Ordered.Cell.prod i = N-t) := by
      intro i hi
      obtain ⟨hmem,hprod,hgr,hgs⟩ := f_cover c f hZ hY hb (mem_filter.mp ht).1 hi
      have hN' := hN t (mem_filter.mp ht).1
      have hprime : (N-SpectralChen.Intervals.Rows.Ordered.Cell.prod i).Prime := by
        rw [hprod,Nat.sub_sub_self hN'.le]
        exact (mem_sample.mp (mem_filter.mp ht).1).2.1
      have hlt : U < N-SpectralChen.Intervals.Rows.Ordered.Cell.prod i := by
        rw [hprod,Nat.sub_sub_self hN'.le]
        exact (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,hprime,hlt⟩,hprod⟩
    have h := transport (N:=N) S (fun t => orderedF (N-t) c.Z c.Y) R
      SpectralChen.Intervals.Rows.Ordered.Cell.prod (f.density N)
      (fun t ht => hN t (mem_filter.mp ht).1) (fun i _ => f.density_nonneg N i) hT
    have hsum : (∑ t ∈ S, reflectedWeight N t c.b/4*fOrders (N-t) c.Z c.M c.Y) =
        ∑ t ∈ S, ∑ i ∈ orderedF (N-t) c.Z c.Y, f.density N i := by
      apply sum_congr rfl
      intro t ht
      rw [← fOrders_card c.Z_le_M c.M_le_Y]
      rw [show (∑ i ∈ orderedF (N-t) c.Z c.Y, f.density N i) =
        ∑ i ∈ orderedF (N-t) c.Z c.Y, reflectedWeight N t c.b/4 by
          apply sum_congr rfl
          intro i hi
          obtain ⟨_,hp,hr,hs⟩ := f_cover c f hZ hY hb (mem_filter.mp ht).1 hi
          exact frame_weight_eq c f hb (mem_filter.mp ht).1 hp hr hs]
      simp [sum_const,nsmul_eq_mul,mul_comm]
    rw [hsum]
    refine h.trans ?_
    unfold R Second.Frames.trueRows SpectralChen.Intervals.Rows.Ordered.Cell.L Second.Frames.reflectedPrime
    rw [sum_filter]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    split <;> ring
  unfold Cell.F₃
  apply div_le_div_of_nonneg_right _ c.positiveNorm.le
  rw [← sum_filter_add_sum_filter_not (sample N) (fun t => U < t)]
  exact (add_le_add hlarge hsmall).trans_eq (add_comm _ _)

end Reflection
end Second.Rows



