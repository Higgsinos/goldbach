import Second.Frames.MiddlePrefixIndex

/-! Read each finite quotient block from its checked integer prefixes.
The positive mixed moments are rounded before addition, so no lower
estimate is introduced by a prefix difference. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 600000

theorem prefix_interval_upper (half omit7 : Bool) (i : ℕ) {l r : ℕ} (h : l≤r) (s : Finset ℕ)
    (hs : s⊆Ioc l r) (h7 : ∀ n∈s,omit7=true→¬7∣n) :
    blockMoment (midRealWeight half) s i≤
      ((midPrefix half omit7 i middleLog r-midPrefix half omit7 i middleLog l:ℕ):ℝ)/middleScale := by
  rw [midPrefix_split half omit7 i middleLog h]
  unfold blockMoment
  refine (sum_le_sum (fun n hn=>midMomentTerm_read (show 1≤n by have h:=(mem_Ioc.mp (hs hn)).1; omega)
    (h7 n hn) (middleLog_read (show 0<n by have h:=(mem_Ioc.mp (hs hn)).1; omega)))).trans ?_
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sum_le_sum_of_subset hs) (by norm_num)

def QuotientBlock.valid (r : QuotientBlock) : Prop := r.left.valid ∧ r.right.valid ∧ r.inner.valid

def QuotientBlock.outerMoment (r : QuotientBlock) (half omit7 : Bool) (i : ℕ) :=
  r.right.moment half omit7 i-r.left.moment half omit7 i

def QuotientBlock.price (r : QuotientBlock) (half omit7 : Bool) (i : ℕ) :=
  let a:=r.outerMoment half omit7 0; let b:=r.outerMoment half omit7 1; let c:=r.outerMoment half omit7 2
  let h:=r.inner.moment half omit7 0; let j:=r.inner.moment half omit7 1; let k:=r.inner.moment half omit7 2
  if i=0 then a*h^2 else if i=1 then b*h^2+2*a*h*j else c*h^2+4*b*h*j+2*a*h*k+2*a*j^2

theorem QuotientBlock.outer_read {r : QuotientBlock} {U i : ℕ} (hr : r.valid) (hg : r.good U) (hi : i≤2) (half omit7 : Bool) :
    blockMoment (midRealWeight half) (quotientSlice omit7 U r) i≤(r.outerMoment half omit7 i:ℝ)/middleScale := by
  unfold QuotientBlock.outerMoment
  rw [r.right.moment_read hr.2.1 half omit7 hi,r.left.moment_read hr.1 half omit7 hi]
  refine prefix_interval_upper half omit7 i hg.1.le _ (fun n hn=>mem_Ioc.mpr (mem_filter.mp hn).2) ?_
  intro n hn
  exact (mem_filter.mp (mem_filter.mp hn).1).2.2

theorem QuotientBlock.inner_read {r : QuotientBlock} {i : ℕ} (hr : r.valid) (hi : i≤2) (half omit7 : Bool) :
    blockMoment (midRealWeight half) (middleRange omit7 r.inner.x) i≤(r.inner.moment half omit7 i:ℝ)/middleScale := by
  rw [r.inner.moment_read hr.2.2 half omit7 hi]
  exact midPrefix_read middleLog _ (filter_subset _ _) (fun n hn=>(mem_filter.mp hn).2.2)
    (fun n hn=>middleLog_read (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp (mem_filter.mp hn).1).1))

theorem blockMoment_nonneg (half : Bool) (s : Finset ℕ) (i : ℕ) : 0≤blockMoment (midRealWeight half) s i := by
  unfold blockMoment
  exact sum_nonneg fun n hn=>mul_nonneg (midRealWeight_nonneg _ _) (pow_nonneg (log_natCast_nonneg _) _)


end
end Second.Frames


