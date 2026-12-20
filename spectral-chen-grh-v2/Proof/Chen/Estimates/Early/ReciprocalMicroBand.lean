import Chen.Estimates.Early.ReciprocalMicroVariation
import Chen.Estimates.Early.ReciprocalMicroMask
import Chen.Estimates.Early.ReciprocalMicroExp
import SpectralChen.Reflection.GlobalOrderedGridTail

noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {p y l : ℕ} {s : Finset ℕ}

def bin (p : ℕ) := ⌈64*log p⌉₊-1

lemma bin_log (hp : p.Prime) : (bin p:ℝ) < 64*log p ∧ 64*log p ≤ (bin p:ℝ)+1 := by
  have h : 0 < 64*log p := mul_pos (by norm_num) (log_pos (by exact_mod_cast hp.one_lt))
  have hc : 0 < ⌈64*log p⌉₊ := Nat.ceil_pos.mpr h
  rw [bin,Nat.cast_sub hc,Nat.cast_one]
  constructor
  · linarith [Nat.ceil_lt_add_one h.le]
  · linarith [Nat.le_ceil (64*log p)]

lemma bin_exp (hp : p.Prime) :
    exp (bin p/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((bin p:ℝ)+1)/64) := by
  have hh := bin_log hp
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← lt_log_iff_exp_lt h,← log_le_iff_le_exp h]
  constructor <;> linarith

def group (s : Finset ℕ) (y j : ℕ) := s.filter fun p => bin p-y = j

def mass (s : Finset ℕ) (y j : ℕ) := (∑ p ∈ group s y j, 1/(p:ℝ)) * E
def price (i : ℕ) := (E+i-1)/i
def feeAt (l i : ℕ) := if i < 834 then 1 else l
def longPrice (l i : ℕ) := if i < 834 then raw i else l * price i

def Above (s : Finset ℕ) (y : ℕ) := ∀ p ∈ s, p.Prime ∧ y ≤ bin p

lemma group_spec (hs : Above s y) (hp : p ∈ group s y i) :
    p.Prime ∧ bin p = y+i := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hp,hy⟩ := hs p hp
  exact ⟨hp,by omega⟩

lemma mass_bound (hlo : 96 ≤ y) (hi : y+i < 834) (hs : Above s y) :
    mass s y i ≤ (raw (y+i):ℝ) := by
  rw [mass,←le_div_iff₀ E_pos]
  apply raw_bound (by omega : 96 ≤ y+i) hi
  intro p hp
  obtain ⟨hp,he⟩ := group_spec hs hp
  rw [←he]
  exact ⟨hp,bin_exp hp⟩

lemma price_bound (hi : 0 < i) : (E:ℝ)/i ≤ price i := by
  have hh := Nat.mod_add_div (E+i-1) i
  have hh' := Nat.mod_lt (E+i-1) hi
  rw [div_le_iff₀ (by positivity)]
  unfold price
  rw [mul_comm]
  exact_mod_cast (show E ≤ i*((E+i-1)/i) by omega)

lemma price_log (hi : 0 < i) :
    (log (((i:ℝ)+1)/64)-log ((i:ℝ)/64))*E ≤ price i := by
  rw [←log_div (by positivity) (by positivity),
    show ((i:ℝ)+1)/64/(i/64) = 1+1/i by field_simp]
  have h := log_le_sub_one_of_pos (show (0:ℝ)<1+1/i by positivity)
  apply le_trans _ (price_bound hi)
  rw [show (E:ℝ)/i = 1/i*E by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) E_pos.le

lemma price_sum (ha : 0 < y+a) (hab : a ≤ b) :
    (log (((y:ℝ)+b)/64)-log (((y:ℝ)+a)/64))*E ≤ ∑ i ∈ Ico a b, (price (y+i):ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb,Nat.cast_succ]
    have hh := price_log (by omega : 0 < y+b)
    rw [Nat.cast_add] at hh
    rw [← add_assoc]
    linarith

lemma mass_range (hs : Above s y) (a b : ℕ) :
    (∑ i ∈ Ico a b, mass s y i) =
      (∑ p ∈ s.filter (fun p => bin p-y ∈ Ico a b), 1/(p:ℝ))*E := by
  simp only [mass,←sum_mul]
  congr 1
  simp only [group,sum_filter]
  rw [sum_comm]
  simp

lemma tail_mass (G : GRH) (hs : Above s y) (ha : 834 ≤ y+a) (h : a ≤ b) :
    (∑ i ∈ Ico a b, mass s y i) ≤ (∑ i ∈ Ico a b, (price (y+i):ℝ)) + 18000000 := by
  have hl : (834:ℝ) ≤ y+(a:ℝ) := by exact_mod_cast ha
  have hb : (a:ℝ) ≤ b := by exact_mod_cast h
  have hu : Grid.stop ≤ ((y:ℝ)+a)/64 := by linarith [Grid.stop_bounds.2]
  have hv : ((y:ℝ)+a)/64 ≤ ((y:ℝ)+b)/64 := by linarith
  rw [mass_range hs]
  have hh := Grid.tail G hu hv (s.filter (fun p => bin p-y ∈ Ico a b)) (by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ico.mp he
    obtain ⟨hp,hy⟩ := hs p hp
    have h₁ : (y:ℝ)+a ≤ bin p := by exact_mod_cast (by omega : y+a ≤ bin p)
    have h₂ : (bin p:ℝ)+1 ≤ y+(b:ℝ) := by exact_mod_cast (by omega : bin p+1 ≤ y+b)
    exact ⟨hp,lt_of_le_of_lt (exp_le_exp.mpr (by linarith)) (bin_exp hp).1,
      (bin_exp hp).2.trans (exp_le_exp.mpr (by linarith))⟩)
  apply (mul_le_mul_of_nonneg_right hh E_pos.le).trans
  rw [add_mul]
  exact add_le_add (price_sum (by omega : 0 < y+a) h) (by norm_num [E])
end SignedReflection.Reciprocal.Micro
