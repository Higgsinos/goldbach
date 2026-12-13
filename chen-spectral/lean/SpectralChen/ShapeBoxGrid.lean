import SpectralChen.ShapeBoxMark

/-!
# Short intervals for a single marked prime

The lower length threshold is applied to the prime before rounding.
Every nonempty slice of the integer interval is an interval in its own
right, including a possible final singleton.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

def index (N L p : ℕ) := ⌊len N p * L⌋₊
def value (L k : ℕ) : ℝ := (k:ℝ)/L

def slice (i N L k : ℕ) :=
  (Icc 1 N).filter fun p => δ i ≤ len N p ∧ index N L p = k

variable {i N L k p q m : ℕ} {F : Form} {C : ℝ}

theorem len_mono (N : ℕ) (hp : 1 ≤ p) (h : p ≤ q) : len N p ≤ len N q :=
  div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast hp : (0:ℝ) < p) (by exact_mod_cast h))
    (log_natCast_nonneg _)

theorem index_mono (N L : ℕ) (hp : 1 ≤ p) (h : p ≤ q) :
    index N L p ≤ index N L q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (len_mono N hp h) (Nat.cast_nonneg L))

theorem index_le (L : ℕ) (hN : 2 ≤ N) (hp : 1 ≤ p) (h : p ≤ N) :
    index N L p ≤ L := by
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  refine (index_mono N L hp h).trans ?_
  simp [index,len,div_self hl.ne']

theorem value_nonneg (L k : ℕ) : 0 ≤ value L k := by unfold value; positivity

theorem close (N p : ℕ) (hL : 0 < L) :
    |value L (index N L p) - len N p| ≤ 1 / (L:ℝ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have ht := Nat.floor_le (mul_nonneg (len_nonneg N p) (Nat.cast_nonneg L))
  rw [value,index,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr ht)),
    neg_sub,sub_le_iff_le_add,← add_div,le_div_iff₀ hp,add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem interval (hN : 2 ≤ N) (h : (slice i N L k).Nonempty) :
    ∃ x y, x ≤ y ∧ y ≤ N ∧ (N:ℝ)^δ i ≤ (x:ℝ)+1 ∧ slice i N L k = Ioc x y := by
  let s := slice i N L k
  let a := s.min' h
  let b := s.max' h
  have ha : a ∈ slice i N L k := min'_mem _ h
  have hb : b ∈ slice i N L k := max'_mem _ h
  have hab : a ≤ b := min'_le _ _ hb
  obtain ⟨ha₁,ha₂,ha₃⟩ := mem_filter.mp ha
  obtain ⟨hb₁,_,hb₃⟩ := mem_filter.mp hb
  have hap := (mem_Icc.mp ha₁).1
  have hbn := (mem_Icc.mp hb₁).2
  refine ⟨a-1,b,by omega,hbn,?_,?_⟩
  · rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel hap]
    exact (rough hN hap).mp ha₂
  ext p
  rw [mem_Ioc]
  constructor
  · intro hp
    have ha' : a ≤ p := min'_le _ _ hp
    have hb' : p ≤ b := le_max' _ _ hp
    omega
  intro hp
  have hp' : a ≤ p := by omega
  have hpp : 1 ≤ p := hap.trans hp'
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp,hp.2.trans hbn⟩,ha₂.trans (len_mono _ hap hp'),?_⟩
  exact le_antisymm ((index_mono N L hpp hp.2).trans_eq hb₃)
    (ha₃.symm.le.trans (index_mono N L hap hp'))

def piece (i N L k : ℕ) (F : Form) (m : ℕ) :=
  ∑ p ∈ m.primeFactors, if p ∈ slice i N L k then coeff i N F (value L k) (m/p) else 0

def total (i N L : ℕ) (F : Form) (m : ℕ) :=
  ∑ p ∈ m.primeFactors, if δ i ≤ len N p then
    coeff i N F (value L (index N L p)) (m/p) else 0

theorem total_eq (i L : ℕ) (F : Form) (hN : 2 ≤ N) (hm : m ∈ center N) :
    total i N L F m = ∑ k ∈ range (L+1), piece i N L k F m := by
  unfold total piece
  rw [sum_comm (s:=range _)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp,hd,hm'⟩ := Nat.mem_primeFactors.mp hp
  have hpn := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm') hd).trans (mem_center.mp hm).1.le
  have hs : index N L p ∈ range (L+1) := mem_range.mpr (Nat.lt_succ_of_le (index_le L hN hp.pos hpn))
  rw [sum_eq_single_of_mem _ hs]
  · simp only [slice,mem_filter,mem_Icc,show 1 ≤ p from hp.pos,hpn,true_and,and_true]
  intro j _ hj
  simp [slice,Ne.symm hj]

end SpectralChen.ShapeBox
