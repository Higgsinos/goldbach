import SpectralChen.Reflection.GlobalOrderedEarlyStage
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

variable {w : Row} {p : ℕ} {s : Finset ℕ}

theorem Tested.at_y (h : Tested w) : (p:ℝ) ≤ exp (w.iy/16) ↔ p ≤ w.y := by
  refine ⟨fun ht => ?_, fun ht => (Nat.cast_le.mpr ht).trans h.Y.1⟩
  exact Nat.lt_succ_iff.mp (by exact_mod_cast ht.trans_lt h.Y.2 : p < w.y+1)

theorem sum_price (f : ℕ → ℕ) (hs : s ⊆ basis.toFinset) :
    ∑ p ∈ s, scale (f p) ≤ scale (basis.map f).sum := by
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => scale_nonneg (f i))).trans
  unfold scale
  rw [←sum_div,←Nat.cast_sum,List.sum_toFinset _ listed.1]

theorem pi_bound (T : List ℕ) (n H : ℕ) (h : n ≤ H)
    (hc : ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 1500 → p ∈ T) :
    shortPrimes n ≤ (T.filter (fun p => p ≤ H)).length + 4 + (H-1500) := by
  let a : Finset ℕ := {2,3,5,7}
  let b := (T.filter (fun p => p ≤ H)).toFinset
  let c := Ioc 1500 H
  have hs : (range (n+1)).filter Nat.Prime ⊆ b ∪ a ∪ c := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have hh := (Nat.lt_succ_iff.mp (mem_range.mp hm)).trans h
    by_cases ht : 1500 < p
    · exact mem_union_right _ (mem_Ioc.mpr ⟨ht,hh⟩)
    apply mem_union_left
    by_cases hl : 11 ≤ p
    · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hc p hp hl (by omega),decide_eq_true hh⟩))
    apply mem_union_right
    exact (show ∀ x : Fin 11, x.val.Prime → x.val ∈ a by decide) ⟨p,by omega⟩ hp
  unfold shortPrimes
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · exact (card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) (by decide))
  simp [c]

theorem InRow.pi (h : InRow N w) : shortPrimes ⌊√N⌋₊ ≤ w.c := by
  rw [h.hc]
  exact pi_bound basis _ _ h.upper (fun _ => listed_prime)

theorem InRow.primes (h : InRow N w) (G : GRH) :
    ∑ p ∈ band N Z (exp (w.iy/16)), S .first N Z p ≤ B .first N Z * scale w.o := by
  have fact (p : ℕ) (hp : p ∈ band N Z (exp (w.iy/16))) :
      p.Prime ∧ 11 ≤ p ∧ p ≤ w.y ∧ p ∈ basis := by
    obtain ⟨hp,hy⟩ := mem_filter.mp hp
    obtain ⟨-,hp,hz⟩ := mem_filter.mp hp
    have hl : 11 ≤ p := by exact_mod_cast (show (10:ℝ)<p from Z_bounds.1.trans_lt hz)
    have ht := h.at_y.mp hy
    exact ⟨hp,hl,ht,listed_prime hp hl (ht.trans h.hym)⟩
  rw [h.ho]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_price w.first (s:=band N Z (exp (w.iy/16))) (fun p hp =>
      List.mem_toFinset.mpr (fact p hp).2.2.2)) (B_pos h.premise.hn .first Z).le)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hl,hy,ht⟩ := fact p hp
  rw [Row.first,ite_eq_left hy]
  exact h.premise.prime_hit G hp hl ht h.hr h.root (hy.trans h.hyr)

def validSquares (N : ℕ) := (outer N Z).filter (fun q => q ≤ ⌊√N⌋₊)
def mult (w : Row) (p : ℕ) : ℕ := if p ≤ w.y then 1 else 2

theorem square_split (h : Tested w) (N : ℕ) :
    (∑ p ∈ band N Z (exp (w.iy/16)), S .first N Z (p^2)) +
    2*(∑ p ∈ outer N (exp (w.iy/16)), S .first N Z (p^2)) =
    ∑ p ∈ validSquares N, mult w p * S .first N Z (p^2) := by
  have he := Corrections.split_outer N
    (show Z ≤ exp (w.iy/16) from le_trans (Z_bounds.2.le.trans
      (show 11 ≤ (w.y:ℝ) by exact_mod_cast h.hy)) h.Y.1)
    (fun p => S .first N Z (p^2))
  rw [show ∑ p ∈ band N Z (exp (w.iy/16)), S .first N Z (p^2) =
        ∑ p ∈ outer N Z, if p ≤ w.y then S .first N Z (p^2) else 0 by
        simp only [SpectralChen.Intervals.Rows.band,sum_filter,h.at_y]] at he ⊢
  let f p := S .first N Z (p^2)
  suffices ht : (∑ p ∈ validSquares N, mult w p * f p) =
      2*(∑ p ∈ outer N Z, f p) - ∑ p ∈ outer N Z, if p ≤ w.y then f p else 0 by
    unfold f at ht
    linarith only [ht,he]
  rw [validSquares,sum_filter,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ≤ ⌊√N⌋₊
  · rw [ite_eq_left hp]
    by_cases hy : p ≤ w.y <;> simp [mult,hy] <;> ring
  have hv : √N < (p:ℝ) := (Nat.floor_lt (sqrt_nonneg _)).mp (lt_of_not_ge hp)
  have hz : N < p^2 := by
    exact_mod_cast (show (N:ℝ) < (p:ℝ)^2 from
      by nlinarith only [hv,sqrt_nonneg (N:ℝ),sq_sqrt (Nat.cast_nonneg N)])
  have hf : f p = 0 := by
    refine sum_eq_zero fun t ht => ite_eq_right ?_
    intro hd
    have hh := (mem_rows.mp ht).1
    exact hz.not_ge ((Nat.le_of_dvd (by omega : 0 < N-t) hd).trans (Nat.sub_le _ _))
  simp [hf]

end SpectralChen.Resolvent.Finite.Early


noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {w : Row} {p : ℕ}

theorem InRow.size (h : InRow N w) : (validSquares N).card ≤ w.c := by
  apply le_trans _ h.pi
  apply card_le_card
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hp).2.1⟩

def outerFee (w : Row) (p : ℕ) := if 1500 < p then
  (w.b:ℝ)/20 * (1/((p:ℝ)-1)-1/(p:ℝ)) else 0

theorem InRow.large (h : InRow N w) :
    (∑ p ∈ validSquares N, outerFee w p) ≤ scale w.tail := by
  unfold outerFee
  rw [← sum_filter,← mul_sum]
  have hu : ∀ p ∈ (validSquares N).filter (fun p => 1500 < p),
      1500 ≤ (p:ℝ)-1 ∧ (p:ℝ) ≤ w.H := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    exact ⟨le_sub_iff_add_le.mpr (by exact_mod_cast ha),Nat.cast_le.mpr ((mem_filter.mp hp).2.trans h.upper)⟩
  rw [Row.tail]
  split
  · rename_i hh
    have hr := SignedReflection.Reciprocal.reciprocal_tail (by norm_num : (0:ℝ) < 1500)
      (show 1500 ≤ (w.H:ℝ) by exact_mod_cast hh.le) _ hu
    apply le_trans (mul_le_mul_of_nonneg_left (hr.trans (sub_le_self _ (by positivity))) (by positivity))
    have he := up_le (U*w.b) 30000 (by decide)
    push_cast at he
    rw [scale,le_div_iff₀ (by unfold U; positivity)]
    exact le_trans (le_of_eq (by ring)) he
  · rename_i hh
    rw [sum_eq_zero,mul_zero]
    · exact scale_nonneg _
    intro p hp
    have ht := (mem_filter.mp (mem_filter.mp hp).1).2.trans h.upper
    have hh' := (mem_filter.mp hp).2
    omega

def smallFee (w : Row) (p : ℕ) := if p ≤ 1500 then scale (w.second p) else 0

theorem InRow.small (h : InRow N w) :
    (∑ p ∈ validSquares N, smallFee w p) ≤ scale w.x := by
  unfold smallFee
  rw [← sum_filter,h.hx]
  apply sum_price
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  obtain ⟨-,hpr,hz⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl : 11 ≤ p := by exact_mod_cast (show (10:ℝ)<p from Z_bounds.1.trans_lt hz)
  exact List.mem_toFinset.mpr (listed_prime hpr hl hh)

theorem InRow.one_square (h : InRow N w) (G : GRH) (hp : p ∈ validSquares N) :
    mult w p * S .first N Z (p^2) ≤
    B .first N Z * (smallFee w p + 2*outerFee w p) + log N := by
  obtain ⟨-,hpr,hz⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl : 11 ≤ p := by exact_mod_cast (show (10:ℝ)<p from Z_bounds.1.trans_lt hz)
  have ht := log_natCast_nonneg N
  rcases le_or_gt p 1500 with hu|hu
  · have hh := h.premise.square_hit G hpr hl (listed_prime hpr hl hu) h.hr h.root h.top
    rw [smallFee,ite_eq_left hu,outerFee,ite_eq_right (not_lt.mpr hu),mul_zero,add_zero]
    unfold mult Row.second
    split
    · simp only [Nat.cast_one,mul_one,one_mul]
      linarith only [hh,ht]
    · rw [Nat.cast_ofNat,show squareFee w.b w.r p * 2 =
          squareFee w.b w.r p + squareFee w.b w.r p by omega,scale_add]
      linarith only [hh]
  · have hz : 3 ≤ Z := by linarith only [Z_bounds.1]
    have hV := density_factor N hz nodup cover vP.ge
    have hh := square_mod_six h.premise.hn hz hpr hV (by norm_num) h.top
    have hy : w.y < p := h.hym.trans_lt hu
    rw [smallFee,ite_eq_right hu.not_ge,outerFee,ite_eq_left hu,zero_add,mult,ite_eq_right hy.not_ge,Nat.cast_ofNat]
    have hv : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
    have hv₁ : 0 < (p:ℝ)-1 := by linarith
    have hv₂ : 0 < (p:ℝ) := by linarith
    rw [show 1/((p:ℝ)-1)-1/(p:ℝ) = 1/((p:ℝ)*(p-1)) by field_simp;ring]
    rw [div_eq_mul_one_div (B _ _ _ * _)] at hh
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2) using 1
    ring

theorem InRow.squares (h : InRow N w) (G : GRH) :
    (∑ p ∈ validSquares N, mult w p * S .first N Z (p^2)) ≤
      B .first N Z * (scale w.x + 2*scale w.tail) + w.c*log N := by
  apply (sum_le_sum fun p hp => h.one_square G hp).trans
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add h.small (mul_le_mul_of_nonneg_left h.large (by norm_num))) (B_pos h.premise.hn .first Z).le)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.size) (log_natCast_nonneg N))

end SpectralChen.Resolvent.Finite.Early


noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {w : Row}

theorem InRow.leading (h : InRow N w) : rate 1 P 0.558 (√N) ≤ scale w.A := by
  have hl := log_bound (a:=466) (b:=100) (x:=105) (by decide) (by decide) (by decide +kernel)
  have hr := h.hr
  have hu := up_le (56*U) w.r h.hr
  have hv : 56/(w.r:ℝ) ≤ scale w.A := by
    rw [scale,Row.A,le_div_iff₀ (by unfold U; positivity),div_mul_eq_mul_div]
    push_cast at hu
    exact hu
  refine le_trans ?_ ((div_le_div_of_nonneg_left (by norm_num) (by positivity) h.root).trans hv)
  have hs := h.premise.pos
  norm_num [rate,P,eta] at hl ⊢
  field_simp
  linarith only [hl]

theorem InRow.loss (h : InRow N w) :
    ((shortPrimes ⌊√N⌋₊:ℝ)+55)*(log N/4) + w.c * log N / 2 ≤
    B .first N Z * scale w.powers := by
  have hr := h.hr
  have hc : (shortPrimes ⌊√N⌋₊:ℝ) ≤ w.c := Nat.cast_le.mpr h.pi
  have ht : ((shortPrimes ⌊√N⌋₊:ℝ)+55)*(log N/4) + w.c * log N / 2 ≤
      (3*w.c+55)*(w.b:ℝ)/64 := by
    linarith only [mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N),
      mul_le_mul_of_nonneg_left h.top (show 0 ≤ 3*(w.c:ℝ)+55 by positivity)]
  have hu := up_le (U*(3*w.c+55)*w.b*3) (10*w.r*w.r) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  have hk : (w.r:ℝ)^2 ≤ N := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h.root 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))
  have hm : (w.r:ℝ)^2 * (5/16) / 6 ≤ B .first N Z :=
    div_le_div_of_nonneg_right (mul_le_mul hk (density N) (by norm_num) (by positivity)) (by norm_num)
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (scale_nonneg _))
  unfold scale Row.powers
  have : 0 < (U:ℝ) := by unfold U; positivity
  rw [←mul_div_assoc,le_div_iff₀ this]
  linarith only [hu]

theorem Tested.allowance (h : Tested w) :
    scale w.A + scale w.powers + scale w.tail + scale w.t +
    (scale w.o + scale w.x)/2 + 0.004 ≤ 1 := by
  have hs := (Nat.cast_le (α:=ℝ)).mpr h.total
  unfold scale
  unfold U at hs ⊢
  push_cast at hs ⊢
  linarith only [hs]

theorem InRow.remaining (h : InRow N w) (G : GRH) :
    B .first N Z * (scale w.t + 0.004) ≤
      S .first N Z 1 - SpectralChen.Intervals.Rows.debit .first N Z (exp (w.iy/16)) := by
  have h₁ := (h.premise.main G).trans (unmarked_short h.premise.pos)
  have h₂ := h.primes G
  have h₃ := h.squares G
  rw [←square_split h.toTested] at h₃
  have hB := (B_pos h.premise.hn .first Z).le
  simp only [SpectralChen.Intervals.Rows.debit,SpectralChen.Intervals.Rows.sq]
  linarith only [h₁,h₂,h₃,h.loss,mul_le_mul_of_nonneg_left h.leading hB,
    mul_le_mul_of_nonneg_left h.toTested.allowance hB]

theorem InRow.success (h : InRow N w) (G : GRH)
    (ht : tripleWeight .first N Z (exp (w.iy/16)) ≤ B .first N Z * scale w.t) :
    B .first N Z * 0.004 ≤ representationWeight .first N Z := by
  have hy : (11:ℝ) ≤ exp (w.iy/16) := (show (11:ℝ) ≤ w.y by exact_mod_cast h.hy).trans h.toTested.Y.1
  have hb : (w.b:ℝ) ≤ 3*w.iy := by exact_mod_cast h.h3
  have hcut := cutoffs_of_log (u:=38/16) (v:=w.iy/16) h.premise.hn
    (by norm_num) (by linarith only [h.top,hb,h.premise.hl]) (by linarith only [h.top,hb])
  have hs := comparison (w:=.first) hcut
  change S .first N Z 1 - SpectralChen.Intervals.Rows.debit .first N Z (exp (w.iy/16)) -
    correction .first N Z (exp (w.iy/16)) ≤ representationWeight .first N Z at hs
  simp [correction] at hs
  linarith only [h.remaining G,hs,ht]

end SpectralChen.Resolvent.Finite.Early
