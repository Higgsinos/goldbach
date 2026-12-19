import SpectralChen.Count.GlobalTriples
import Mathlib.Data.Nat.Totient

/-! Recursion for the actual prime rows. Debits for a shifted call
are estimated on the opposite side of the bracket. -/

noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset
variable {N p d t k j : ℕ} {z y : ℝ} {s : Finset ℕ}

/-- Active prime coordinates. -/
def active (N : ℕ) (z : ℝ) :=
  (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)

theorem mem_active : p ∈ active N z ↔
    (p : ℝ) ≤ z ∧ p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := by
  simp only [active,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hl,hp,h3,hnd⟩
    have hz : 0 ≤ z := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hl
      omega
    exact ⟨(Nat.le_floor_iff hz).mp hl,hp,h3,hnd⟩
  · rintro ⟨hl,hp,h3,hnd⟩
    exact ⟨Nat.le_floor hl,hp,h3,hnd⟩

def selected (N : ℕ) (s : Finset ℕ) :=
  (rows .quadratic N 0).filter (fun t => ∀ p ∈ s, ¬ p ∣ N-t)

theorem prime_rows (he : Even N) (z : ℝ) :
    selected N (active N z) = rows .quadratic N z := by
  ext t
  simp only [selected, mem_filter, mem_rows]
  constructor
  · rintro ⟨⟨ht,hp,hc,hf,hu,_⟩,h⟩
    refine ⟨ht,hp,hc,hf,hu,?_⟩
    intro p hpm
    obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hpm
    have hc' : p.Coprime N :=
      ((Nat.coprime_self_sub_left ht.le).mpr hc).of_dvd_left hd
    have hnd : ¬ p ∣ N := fun hd' => hp.ne_one (hc'.eq_one_of_dvd hd')
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      have hn : p ≠ 2 := fun h => hnd (h.symm ▸ even_iff_two_dvd.mp he)
      omega
    exact lt_of_not_ge fun hl => h p (mem_active.mpr ⟨hl,hp,hp3,hnd⟩) hd
  · rintro ⟨ht,hp,hc,hf,hu,hr⟩
    refine ⟨⟨ht,hp,hc,hf,hu,fun p hpm => by exact_mod_cast Nat.pos_of_mem_primeFactors hpm⟩,?_⟩
    intro p hpm hd
    obtain ⟨hl,hp',-⟩ := mem_active.mp hpm
    exact (hr p (hp'.mem_primeFactors hd (by omega))).not_ge hl

def progression (N : ℕ) (s : Finset ℕ) (d : ℕ) :=
  ∑ t ∈ selected N s, if d ∣ N-t then weight .quadratic N t else 0

theorem progression_full (he : Even N) (z : ℝ) (d : ℕ) :
    progression N (active N z) d = S .quadratic N z d := by
  rw [progression,prime_rows he,S]

theorem progression_insert (N : ℕ) (s : Finset ℕ) (h : d.Coprime p) :
    progression N (insert p s) d = progression N s d - progression N s (d*p) := by
  have hsel : selected N (insert p s) = (selected N s).filter (fun t => ¬ p ∣ N-t) := by
    ext t
    simp [selected,and_left_comm,and_comm]
  unfold progression
  rw [hsel,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hiff : d*p ∣ N-t ↔ d ∣ N-t ∧ p ∣ N-t :=
    ⟨fun hd => ⟨dvd_trans (dvd_mul_right d p) hd,dvd_trans (dvd_mul_left p d) hd⟩,
      fun hd => h.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
  by_cases hp : p ∣ N-t <;> simp [hiff,hp]

def main (N : ℕ) (s : Finset ℕ) : ℝ :=
  (N : ℝ) * (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))) / 6

def observed (N : ℕ) (s : Finset ℕ) (d : ℕ) :=
  (d.totient : ℝ) * progression N s d

theorem main_full (N : ℕ) (z : ℝ) : main N (active N z) = B .quadratic N z := rfl

theorem main_pos (hn : 0 < N) (hs : ∀ p ∈ s, 3 ≤ p) : 0 < main N s := by
  unfold main
  have hprod : 0 < ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1)) := by
    refine prod_pos fun p hp => ?_
    have h : (3 : ℝ) ≤ p := by exact_mod_cast hs p hp
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
  positivity

theorem observed_nonneg (N d : ℕ) (s : Finset ℕ) : 0 ≤ observed N s d := by
  refine mul_nonneg (by positivity) (sum_nonneg fun t ht => ?_)
  split
  · exact weight_nonneg (mem_filter.mp ht).1
  · exact le_rfl

theorem main_insert (N : ℕ) (hp : 3 ≤ p) (hs : p ∉ s) :
    ((p:ℝ)-1) * main N (insert p s) = ((p:ℝ)-2) * main N s := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ)-1 ≠ 0 := by linarith
  rw [main,main,prod_insert hs]
  field_simp
  ring

theorem observed_insert (N : ℕ) (s : Finset ℕ) (hp : p.Prime) (hd : d.Coprime p) :
    ((p:ℝ)-1) * observed N (insert p s) d =
      ((p:ℝ)-1) * observed N s d - observed N s (d*p) := by
  simp only [observed,progression_insert N s hd,Nat.totient_mul hd,Nat.totient_prime hp,
    Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  ring

/-- The two deficits are relative to the main term. No division by a
possibly empty prime count is needed. -/
def Within (N : ℕ) (s : Finset ℕ) (d : ℕ) (U D : ℝ) : Prop :=
  observed N s d ≤ (1+U)*main N s ∧ (1-D)*main N s ≤ observed N s d

def advance (p : ℕ) (x y : ℝ) := x + (x+y)/((p : ℝ)-2)

variable {U D U' D' : ℝ}

theorem Within.upper (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p)
    (hl : (1-D')*main N s ≤ observed N s (d*p)) :
    observed N (insert p s) d ≤ (1+advance p U D')*main N (insert p s) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h1 : 0 < (p : ℝ)-1 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  apply (mul_le_mul_iff_right₀ h1).mp
  rw [observed_insert N s hp hd, mul_left_comm _ (1 + _), main_insert N hp3 hs]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h.1 h1.le) hl).trans_eq ?_
  unfold advance
  field_simp
  ring

theorem Within.lower (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p)
    (hu : observed N s (d*p) ≤ (1+U')*main N s) :
    (1-advance p D U')*main N (insert p s) ≤ observed N (insert p s) d := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h1 : 0 < (p : ℝ)-1 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  apply (mul_le_mul_iff_right₀ h1).mp
  rw [observed_insert N s hp hd, mul_left_comm _ (1 - _), main_insert N hp3 hs]
  refine le_trans (le_of_eq ?_) (sub_le_sub (mul_le_mul_of_nonneg_left h.2 h1.le) hu)
  unfold advance
  field_simp
  ring

theorem Within.step (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p)
    (h' : Within N s (d*p) U' D') :
    Within N (insert p s) d (advance p U D') (min 1 (advance p D U')) := by
  refine ⟨h.upper hp hp3 hs hd h'.2, ?_⟩
  rcases le_total 1 (advance p D U') with h1 | h1
  · rw [min_eq_left h1, sub_self, zero_mul]
    exact observed_nonneg _ _ _
  · rw [min_eq_right h1]
    exact h.lower hp hp3 hs hd h'.1

theorem Within.stop (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p) :
    Within N (insert p s) d (advance p U 1) 1 := by
  refine ⟨h.upper hp hp3 hs hd ?_, ?_⟩ <;>
    rw [sub_self, zero_mul] <;> exact observed_nonneg _ _ _

theorem Within.weaken (h : Within N s d U D) (hm : 0 ≤ main N s)
    (hu : U ≤ U') (hl : D ≤ D') : Within N s d U' D' :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) hm),
    (mul_le_mul_of_nonneg_right (by linarith) hm).trans h.2⟩

theorem Within.meet (h : Within N s d U D) (h' : Within N s d U' D') :
    Within N s d (min U U') (min D D') := by
  constructor
  · rcases le_total U U' with h1 | h1
    · rw [min_eq_left h1]; exact h.1
    · rw [min_eq_right h1]; exact h'.1
  · rcases le_total D D' with h1 | h1
    · rw [min_eq_left h1]; exact h.2
    · rw [min_eq_right h1]; exact h'.2

/-- A shifted call has enough capacity for both its modulus and all
pending products. The reserve c allows cheaper costs at the first primes. -/
def Fits (N d k : ℕ) (h c : ℝ) : Prop :=
  (d : ℝ) * Real.exp (k*h+c) < Real.exp (Real.log N/2)

variable {h c c' : ℝ}

theorem Fits.unshift (fit : Fits N d k h c') (hc : c ≤ c') : Fits N d k h c := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add_right hc _)) (Nat.cast_nonneg d)) fit

theorem Fits.shift (fit : Fits N d k h c') (hjk : j ≤ k)
    (hcost : (p:ℝ) * Real.exp c ≤ Real.exp (j*h+c')) :
    Fits N (d*p) (k-j) h c := by
  unfold Fits
  rw [Nat.cast_mul,Nat.cast_sub hjk]
  calc
    _ = (d : ℝ) * Real.exp (((k:ℝ)-j)*h) * ((p:ℝ)*Real.exp c) := by
      rw [Real.exp_add]; ring
    _ ≤ (d : ℝ) * Real.exp (((k:ℝ)-j)*h) * Real.exp (j*h+c') :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (d : ℝ) * Real.exp (k*h+c') := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ < _ := fit

theorem Fits.strict (fit : Fits N d k h c) (hh : 0 ≤ h) (hc : 0 ≤ c) :
    (d : ℝ) < Real.exp (Real.log N/2) :=
  lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg d)
    (Real.one_le_exp_iff.mpr (by positivity))) fit

theorem Fits.square (fit : Fits N d k h c) (hn : 0 < N)
    (hh : 0 ≤ h) (hc : 0 ≤ c) : d^2 < N := by
  have hlt := fit.strict hh hc
  have hsq : (d : ℝ)^2 < (Real.exp (Real.log N/2))^2 := by gcongr
  rw [← Real.exp_nat_mul,
    show (↑(2:ℕ) : ℝ) * (Real.log N / 2) = Real.log N by norm_num; ring,
    Real.exp_log (by exact_mod_cast hn)] at hsq
  exact_mod_cast hsq

structure Bounds where
  upper : ℕ → ℝ
  lower : ℕ → ℝ

def Bounds.next (v : Bounds) (p j : ℕ) : Bounds where
  upper k := advance p (v.upper k) (if j ≤ k then v.lower (k-j) else 1)
  lower k := if j ≤ k then min 1 (advance p (v.lower k) (v.upper (k-j))) else 1

def Valid (N : ℕ) (s : Finset ℕ) (h c : ℝ) (v : Bounds) : Prop :=
  ∀ d k : ℕ, 0 < d → d.Coprime N → (∀ p ∈ s, d.Coprime p) →
    Fits N d k h c → Within N s d (v.upper k) (v.lower k)

theorem Valid.next {v : Bounds} (hv : Valid N s h c v)
    (hs : ∀ q ∈ s, q.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : ¬ p ∣ N) (hps : p ∉ s)
    (hc : c ≤ c') (hcost : (p:ℝ) * Real.exp c ≤ Real.exp (j*h+c')) :
    Valid N (insert p s) h c' (v.next p j) := by
  intro d k hd hn hdv hfit
  have hd' : d.Coprime p := hdv _ (mem_insert_self _ _)
  have ha : ∀ q ∈ s, d.Coprime q := fun q hq => hdv q (mem_insert_of_mem hq)
  have base := hv d k hd hn ha (hfit.unshift hc)
  by_cases hj : j ≤ k
  · have hb : ∀ q ∈ s, (d*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨ha q hq, (Nat.coprime_primes hp (hs q hq)).mpr
        (fun e => hps (e.symm ▸ hq))⟩
    have hchild := hv (d*p) (k-j) (Nat.mul_pos hd hp.pos)
      (Nat.coprime_mul_iff_left.mpr ⟨hn, hp.coprime_iff_not_dvd.mpr hpn⟩)
      hb (hfit.shift hj hcost)
    simpa only [Bounds.next,hj,ite_true] using base.step hp hp3 hps hd' hchild
  · simpa only [Bounds.next,hj,ite_false] using base.stop hp hp3 hps hd'

/-- The starting error concerns a single unrestricted progression on
the prime sample. Multiplication by the totient removes its denominator. -/
theorem initial {E : ℝ} (hd : 0 < d)
    (he : |progression N ∅ d - main N ∅ / d.totient| ≤ E)
    (hu : (d.totient : ℝ)*E ≤ U * main N ∅) (hl : (d.totient : ℝ)*E ≤ D * main N ∅) :
    Within N ∅ d U D := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have h₃ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at h₃ h₄
  unfold Within observed
  constructor <;> linarith only [h₃,h₄,hu,hl]


/-- A short linear combination of unrestricted congruence tests. The
coefficients may be signed and the external modulus is included in each index. -/
structure Projection where
  support : Finset ℕ
  coeff : ℕ → ℝ

namespace Projection

def test (f : Projection) (m : ℕ) :=
  ∑ r ∈ f.support, if r ∣ m then f.coeff r else 0

def principal (f : Projection) (N : ℕ) :=
  ∑ r ∈ f.support, f.coeff r * (main N ∅ / r.totient)

def error (f : Projection) (N : ℕ) :=
  ∑ r ∈ f.support, f.coeff r * (progression N ∅ r - main N ∅ / r.totient)

def supported (f : Projection) (N : ℕ) : Prop :=
  ∀ r ∈ f.support, 0 < r ∧ r.Coprime N ∧ r^2 < N

theorem expand (f : Projection) (N : ℕ) :
    (∑ t ∈ selected N ∅, weight .quadratic N t * f.test (N-t)) =
      f.principal N + f.error N := by
  simp only [test,principal,error,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_add, add_sub_cancel,progression,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split <;> ring

def target (s : Finset ℕ) (d m : ℕ) : ℝ :=
  if (∀ p ∈ s, ¬ p ∣ m) ∧ d ∣ m then 1 else 0

theorem target_expand (N d : ℕ) (s : Finset ℕ) :
    (∑ t ∈ selected N ∅, weight .quadratic N t * target s d (N-t)) =
      progression N s d := by
  simp only [progression,selected,sum_filter,target,notMem_empty,IsEmpty.forall_iff,
    forall_const,ite_true]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : ∀ p ∈ s, ¬ p ∣ N-t
  · rw [ite_eq_left h]
    simp only [and_iff_right h]
    split <;> ring
  · rw [ite_eq_right h,ite_eq_right (fun h' => h h'.1),mul_zero]

/-- These hypotheses separate the exact pointwise check, the signed
arithmetic errors, and the numerical principal-term inequalities. -/
def Local (N : ℕ) (s : Finset ℕ) (d : ℕ) (U D : ℝ) : Prop :=
  ∃ (f g : Projection) (a b : ℝ),
    f.supported N ∧ g.supported N ∧
    (∀ m : ℕ, g.test m ≤ target s d m ∧ target s d m ≤ f.test m) ∧
    |f.error N| ≤ a ∧ |g.error N| ≤ b ∧
    (d.totient : ℝ) * (f.principal N + a) ≤ (1+U)*main N s ∧
    (1-D)*main N s ≤ (d.totient : ℝ) * (g.principal N - b)

theorem Local.within (hl : Local N s d U D) : Within N s d U D := by
  obtain ⟨f,g,a,b,_,_,h,ha,hb,hu,hd⟩ := hl
  have ht : ∀ t ∈ selected N ∅, 0 ≤ weight .quadratic N t :=
    fun _ h => weight_nonneg (mem_filter.mp h).1
  have h1 := sum_le_sum (fun t h' => mul_le_mul_of_nonneg_left (h (N-t)).2 (ht t h'))
  have h2 := sum_le_sum (fun t h' => mul_le_mul_of_nonneg_left (h (N-t)).1 (ht t h'))
  rw [target_expand, expand] at h1 h2
  refine ⟨(mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d.totient)).trans hu,
    hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d.totient))⟩
  · exact h1.trans (add_le_add_right (abs_le.mp ha).2 _)
  · linarith only [h2,(abs_le.mp hb).1]

end Projection

/-- A derivation uses independent progression estimates at the empty
prefix, or local estimates on a chosen initial block. -/
inductive Plan (N : ℕ) (h : ℝ) : Finset ℕ → ℝ → Bounds → Prop
  | start (c : ℝ) (v : Bounds) (hn : 0 < N) (hh : 0 ≤ h) (hc : 0 ≤ c)
      (input : ∀ d k : ℕ, 0 < d → d.Coprime N → d^2 < N → Fits N d k h c → ∃ E : ℝ,
        |progression N ∅ d - main N ∅ / d.totient| ≤ E ∧
        (d.totient : ℝ)*E ≤ v.upper k * main N ∅ ∧
        (d.totient : ℝ)*E ≤ v.lower k * main N ∅) :
      Plan N h ∅ c v
  | head {s : Finset ℕ} {c : ℝ} {v : Bounds} (small : s.card ≤ 24)
      (hh : 0 ≤ h) (hc : 0 ≤ c)
      (input : ∀ d k : ℕ, 0 < d → d.Coprime N → (∀ p ∈ s, d.Coprime p) →
        Fits N d k h c → Projection.Local N s d (v.upper k) (v.lower k)) :
      Plan N h s c v
  | next {s : Finset ℕ} {c c' : ℝ} {v : Bounds} {p j : ℕ}
      (prev : Plan N h s c v)
      (primes : ∀ q ∈ s, q.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
      (hpn : ¬ p ∣ N) (hps : p ∉ s)
      (hc : c ≤ c') (hcost : (p:ℝ) * Real.exp c ≤ Real.exp (j*h+c')) :
      Plan N h (insert p s) c' (v.next p j)
  | merge {s : Finset ℕ} {c : ℝ} {v₁ v₂ : Bounds}
      (left : Plan N h s c v₁) (right : Plan N h s c v₂) :
      Plan N h s c ⟨fun k => min (v₁.upper k) (v₂.upper k),
        fun k => min (v₁.lower k) (v₂.lower k)⟩
  | relax {s : Finset ℕ} {c : ℝ} {v v' : Bounds} (prev : Plan N h s c v)
      (hn : 0 < N) (hs : ∀ p ∈ s, 3 ≤ p)
      (hu : ∀ k, v.upper k ≤ v'.upper k) (hl : ∀ k, v.lower k ≤ v'.lower k) :
      Plan N h s c v'

theorem Plan.valid {v : Bounds} (hp : Plan N h s c v) : Valid N s h c v := by
  induction hp with
  | start c v hN hh hc input =>
    intro d k hd hn _ hfit
    obtain ⟨_,he,hu,hl⟩ := input d k hd hn (hfit.square hN hh hc) hfit
    exact initial hd he hu hl
  | head _ _ _ input => exact fun d k hd hn hs hf => (input d k hd hn hs hf).within
  | next _ hs hp hp3 hpn hps hc hcost ih => exact ih.next hs hp hp3 hpn hps hc hcost
  | merge _ _ i₁ i₂ =>
    intro d k hd hn hc hf
    exact (i₁ d k hd hn hc hf).meet (i₂ d k hd hn hc hf)
  | relax _ hn hs hu hl ih =>
    intro d k hd hn' hc hf
    exact (ih d k hd hn' hc hf).weaken (main_pos hn hs).le (hu k) (hl k)

end SpectralChen.Intervals.Rows
