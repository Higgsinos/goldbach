import Second.Early.Cell

/-! The ordinary mark and the reflected row share the same credit for
actual primes dividing N. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows
open scoped Classical

def inactiveBand (N : ℕ) (Z Y : ℝ) : Finset ℕ :=
  (range (N+1)).filter (fun q : ℕ => q.Prime ∧ q ∣ N ∧ Z<log q ∧ log q≤Y)

def inactiveMark (N : ℕ) (Z Y : ℝ) : ℝ :=
  ∑ q ∈ inactiveBand N Z Y, 1/((q:ℝ)-1)

theorem inactiveMark_nonneg (N : ℕ) (Z Y : ℝ) : 0 ≤ inactiveMark N Z Y := by
  unfold inactiveMark
  apply sum_nonneg
  intro q hq
  have h : (1:ℝ)<q := by exact_mod_cast (mem_filter.mp hq).2.1.one_lt
  positivity

theorem active_inactive_disjoint (N : ℕ) (Z Y : ℝ) :
    Disjoint (activeBand N Z Y) (inactiveBand N Z Y) := by
  rw [Finset.disjoint_left]
  intro q ha hi
  have h := (mem_filter.mp (mem_filter.mp ha).1).2.2.1
  exact h (mem_filter.mp hi).2.2.1

theorem ordinary_inactive_le {N : ℕ} {Z Y ε : ℝ} (hε : 0 ≤ ε) (W : ℕ→ℝ) (shift : ℕ→ℕ)
    (hW : ∀ i,1 ≤ W i) :
    inactiveMark N Z Y ≤ (1+ε)*∑ q ∈ inactiveBand N Z Y,W (shift q)/((q:ℝ)-1) := by
  rw [inactiveMark,mul_sum]
  apply sum_le_sum
  intro q hq
  have hq' : (1:ℝ)<q := by exact_mod_cast (mem_filter.mp hq).2.1.one_lt
  have h := hW (shift q)
  have hm := mul_nonneg hε (show 0 ≤ W (shift q) by linarith)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith only [h,hm]) (by linarith)

/-- The common debit admits an already combined signed diagonal and
reflected row price, so an arithmetic credit is used exactly once. -/
theorem shortCell_positive_of_combined_prices {N : ℕ} {Z Y b : ℝ} (hN : 0 < N) (hb0 : 14 ≤ b)
    (hz : 0 ≤ Z) (hy : Z ≤ Y) (hb : log N < b)
    (hcut : b ≤ Z+3*Y) (hsize : b ≤ 19*Z)
    (fLoss book restore : ℝ)
    (hfLoss : 0 ≤ fLoss) (hbook : 0 ≤ book) (hr : 0 ≤ restore)
    (hf : let c := shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize
      1-fLoss ≤ c.starAverage c.FF)
    (hj : let c := shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize
      c.starAverage (fun t => c.J t*c.VV t)+(1+2*c.θ)*c.F₃ ≤ (1+2*c.θ)*book)
    (hrestore : ((baseCount N:ℝ)+55+19*(if exp Z≤53 then 0 else exp Z))*(log N/4)/
       normalizer N Z ≤ restore)
    (hgap : fLoss+book+restore < 1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  let c := shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize
  have ht : 0 ≤ c.θ := c.theta_nonneg
  have ht' : c.θ ≤ 1/15000 := (shortTheta_range hN hb0 (normalizer_pos hN Z) (normalizer_le N Z)).2
  have hZ : c.Z=Z := rfl
  have hB : c.Bstar=normalizer N Z := rfl
  have hbound := c.signed_diagonal_restore (d:=18) hN
    (hb.trans_le (by rw [hZ]; norm_num; exact hsize)) (by norm_num)
  rw [hZ,hB] at hbound
  norm_num at hbound hrestore
  have h1 : book ≤ 1 := by linarith
  have h2 := mul_le_mul ht' h1 hbook (by norm_num : (0:ℝ)≤1/15000)
  apply c.short_positive_count hN (by change 0 < b; linarith) rfl
    (shortCell_Cmass hN hb0 hz hy hb.le hcut hsize)
    (fun t _ => shortCell_Bmass hN hb0 hz hy hb.le hcut hsize t)
  change 0.00210 < c.average c.FF-c.average (fun t => c.J t*c.VV t)-(1+2*c.θ)*c.F₃
  change 1-fLoss ≤ c.starAverage c.FF at hf
  change c.starAverage (fun t => c.J t*c.VV t)+(1+2*c.θ)*c.F₃ ≤ (1+2*c.θ)*book at hj
  linarith only [hgap,hf,hj,hbound,hrestore,h2]

end Second.Early
