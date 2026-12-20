import Second.Rows.Reflection
import Second.Frames.AsymFrame

/-! The BBH reflected charge on the asymmetric medium/high rectangle. -/
noncomputable section
namespace Second.Rows.Reflection

open Finset
open scoped Classical

def rightAssoc : ((ℕ × ℕ) × ℕ) ↪ Triple :=
  ⟨fun p => (p.1.1,p.1.2,p.2),by
    intro p q h
    rcases p with ⟨⟨a,b⟩,d⟩
    rcases q with ⟨⟨a',b'⟩,d'⟩
    simp at h ⊢
    tauto⟩

def gTriples (m : ℕ) (M Y : ℝ) : Finset Triple := (orderedG m M Y).map rightAssoc

def gRows (f : Second.Frames.AsymFrame) (N U : ℕ) : Finset Triple :=
  f.sample.filter fun i => (N-SpectralChen.Intervals.Rows.Ordered.Cell.prod i).Prime ∧
    U < N-SpectralChen.Intervals.Rows.Ordered.Cell.prod i

theorem g_cover {N : ℕ} (c : Cell N) (f : Second.Frames.AsymFrame)
    (hshort : ∀ q ∈ activeBand N c.M c.Y, q ∈ f.short)
    (hmed : ∀ q : ℕ, q.Prime → c.M < Real.log q → Real.log q ≤ c.Y →
      q ∈ f.long₁ ∧ f.g₁ q = 1)
    (hhigh : ∀ q : ℕ, q.Prime → c.Y < Real.log q → Real.log q ≤ 2*c.Y →
      q ∈ f.long₂ ∧ f.g₂ q = 1)
    {t : ℕ} (ht : t ∈ sample N) {i : Triple} (hi : i ∈ gTriples (N-t) c.M c.Y) :
    i ∈ f.sample ∧ SpectralChen.Intervals.Rows.Ordered.Cell.prod i = N-t ∧
      f.g₁ i.2.1 = 1 ∧ f.g₂ i.2.2 = 1 := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  obtain ⟨hmem,hprod⟩ := mem_filter.mp hj
  obtain ⟨hqr,hs⟩ := mem_product.mp hmem
  obtain ⟨hq,hr,hne⟩ := mem_offDiag.mp hqr
  obtain ⟨hq',hqM,hqY⟩ := mem_filter.mp hq
  obtain ⟨hr',hrM,hrY⟩ := mem_filter.mp hr
  obtain ⟨hs',hsY⟩ := mem_filter.mp hs
  have hqP := Nat.prime_of_mem_primeFactors hq'
  have hrP := Nat.prime_of_mem_primeFactors hr'
  have hsP := Nat.prime_of_mem_primeFactors hs'
  have hq0 : (j.1.1:ℝ) ≠ 0 := by exact_mod_cast hqP.ne_zero
  have hr0 : (j.1.2:ℝ) ≠ 0 := by exact_mod_cast hrP.ne_zero
  have hs0 : (j.2:ℝ) ≠ 0 := by exact_mod_cast hsP.ne_zero
  have hsum := c.row_log ht
  rw [← hprod,Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero hq0 hr0) hs0,
    Real.log_mul hq0 hr0] at hsum
  have hsu : Real.log j.2 ≤ 2*c.Y := by linarith [c.cut₂]
  have hqA := factors_mem_active ht hq' hqM
  have hqS := hshort j.1.1 (mem_filter.mpr ⟨hqA,hqY⟩)
  obtain ⟨hrS,hgr⟩ := hmed j.1.2 hrP hrM hrY
  obtain ⟨hsS,hgs⟩ := hhigh j.2 hsP hsY hsu
  exact ⟨mem_product.mpr ⟨hqS,mem_product.mpr ⟨hrS,hsS⟩⟩,hprod,hgr,hgs⟩

theorem g_weight_eq {N : ℕ} (c : Cell N) (f : Second.Frames.AsymFrame)
    (hb : f.kernel.b = c.b) (ha : f.a = 1/6)
    {t : ℕ} (ht : t ∈ sample N) {i : Triple}
    (hprod : SpectralChen.Intervals.Rows.Ordered.Cell.prod i = N-t)
    (hr : f.g₁ i.2.1 = 1) (hs : f.g₂ i.2.2 = 1) :
    f.density N i = reflectedWeight N t c.b/6 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := (mem_sample.mp ht).1; omega)
  have hq : ((N-t:ℕ):ℝ)/N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast Nat.sub_le N t)
  have hq' : 0 ≤ ((N-t:ℕ):ℝ)/N := by positivity
  unfold Second.Frames.AsymFrame.density reflectedWeight
  rw [hprod,hr,hs,hb,ha]
  unfold SpectralChen.Intervals.Rows.Ordered.Cell.W SpectralChen.Intervals.Rows.Ordered.Cell.w
    SpectralChen.Intervals.Rows.Ordered.Cell.correction W w
  rw [ite_eq_left ⟨hq',hq⟩,hb]
  ring

theorem G₃_frame {N : ℕ} (c : Cell N) (f : Second.Frames.AsymFrame)
    (hb : f.kernel.b = c.b) (ha : f.a = 1/6) (hf : f.nonnegative)
    (hshort : ∀ q ∈ activeBand N c.M c.Y, q ∈ f.short)
    (hmed : ∀ q : ℕ, q.Prime → c.M < Real.log q → Real.log q ≤ c.Y →
      q ∈ f.long₁ ∧ f.g₁ q = 1)
    (hhigh : ∀ q : ℕ, q.Prime → c.Y < Real.log q → Real.log q ≤ 2*c.Y →
      q ∈ f.long₂ ∧ f.g₂ q = 1)
    (U : ℕ) :
    c.G₃ ≤ (c.b*U+∑ i ∈ gRows f N U, f.density N i)/c.Bstar := by
  let S := (sample N).filter fun t => U < t
  let R := gRows f N U
  have hN : ∀ t ∈ sample N, t < N := fun t ht => (mem_sample.mp ht).1
  have hweight (t : ℕ) (ht : t ∈ sample N) :
      0 ≤ reflectedWeight N t c.b ∧ reflectedWeight N t c.b ≤ c.b/4 := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := hN t ht; omega)
    have hq0 : 0 ≤ ((N-t:ℕ):ℝ)/N := by positivity
    have hq1 : ((N-t:ℕ):ℝ)/N ≤ 1 := (div_le_one hn).2 (by exact_mod_cast Nat.sub_le N t)
    have hw := f.kernel.W_bounds (((N-t:ℕ):ℝ)/N)
    unfold SpectralChen.Intervals.Rows.Ordered.Cell.W SpectralChen.Intervals.Rows.Ordered.Cell.w
      SpectralChen.Intervals.Rows.Ordered.Cell.correction at hw
    rw [ite_eq_left ⟨hq0,hq1⟩,hb] at hw
    have hcup : w (((N-t:ℕ):ℝ)/N) ≤ 1/4 := by unfold w; nlinarith [sq_nonneg (((N-t:ℕ):ℝ)/N-1/2)]
    have hb0 : 0 < c.b := hb ▸ f.kernel.bpos
    unfold reflectedWeight W
    exact ⟨mul_nonneg hb0.le hw.1,
      (mul_le_mul_of_nonneg_left (hw.2.trans hcup) hb0.le).trans_eq (by ring)⟩
  have horders (t : ℕ) : gOrders (N-t) c.Z c.M c.Y ≤ 2 := by
    unfold gOrders
    split_ifs <;> norm_num
  have hsmall :
      (∑ t ∈ (sample N).filter (fun t => ¬ U < t),
        reflectedWeight N t c.b/6*gOrders (N-t) c.Z c.M c.Y) ≤ c.b*U := by
    have hb0 : 0 ≤ c.b := (hb ▸ f.kernel.bpos).le
    calc
      _ ≤ ∑ t ∈ (sample N).filter (fun t => ¬ U < t), c.b := by
        refine sum_le_sum fun t ht => ?_
        have hw := hweight t (mem_filter.mp ht).1
        have ho : ((gOrders (N-t) c.Z c.M c.Y):ℝ) ≤ 2 := by exact_mod_cast horders t
        have h := mul_le_mul (show reflectedWeight N t c.b/6 ≤ c.b/24 by linarith [hw.2])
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
      (∑ t ∈ S, reflectedWeight N t c.b/6*gOrders (N-t) c.Z c.M c.Y) ≤
        ∑ i ∈ R, f.density N i := by
    have hT (t : ℕ) (ht : t ∈ S) :
        gTriples (N-t) c.M c.Y ⊆ R.filter (fun i =>
          SpectralChen.Intervals.Rows.Ordered.Cell.prod i = N-t) := by
      intro i hi
      obtain ⟨hmem,hprod,hgr,hgs⟩ := g_cover c f hshort hmed hhigh (mem_filter.mp ht).1 hi
      have hN' := hN t (mem_filter.mp ht).1
      have hprime : (N-SpectralChen.Intervals.Rows.Ordered.Cell.prod i).Prime := by
        rw [hprod,Nat.sub_sub_self hN'.le]
        exact (mem_sample.mp (mem_filter.mp ht).1).2.1
      have hlt : U < N-SpectralChen.Intervals.Rows.Ordered.Cell.prod i := by
        rw [hprod,Nat.sub_sub_self hN'.le]
        exact (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,hprime,hlt⟩,hprod⟩
    have h := transport (N:=N) S (fun t => gTriples (N-t) c.M c.Y) R
      SpectralChen.Intervals.Rows.Ordered.Cell.prod (f.density N)
      (fun t ht => hN t (mem_filter.mp ht).1)
      (fun i hi => f.density_nonneg N hf (mem_filter.mp hi).1) hT
    have hsum : (∑ t ∈ S, reflectedWeight N t c.b/6*gOrders (N-t) c.Z c.M c.Y) =
        ∑ t ∈ S, ∑ i ∈ gTriples (N-t) c.M c.Y, f.density N i := by
      apply sum_congr rfl
      intro t ht
      rw [← gOrders_card c.Z_le_M c.M_le_Y, ← card_map (f:=rightAssoc)]
      rw [show (∑ i ∈ gTriples (N-t) c.M c.Y, f.density N i) =
        ∑ i ∈ gTriples (N-t) c.M c.Y, reflectedWeight N t c.b/6 by
          apply sum_congr rfl
          intro i hi
          obtain ⟨_,hp,hr,hs⟩ := g_cover c f hshort hmed hhigh (mem_filter.mp ht).1 hi
          exact g_weight_eq c f hb ha (mem_filter.mp ht).1 hp hr hs]
      simp [gTriples,sum_const,nsmul_eq_mul,mul_comm]
    rw [hsum]
    exact h
  unfold Cell.G₃
  apply div_le_div_of_nonneg_right _ c.positiveNorm.le
  rw [← sum_filter_add_sum_filter_not (sample N) (fun t => U < t)]
  exact (add_le_add hlarge hsmall).trans_eq (add_comm _ _)

end Second.Rows.Reflection

