import SpectralChen.Count.Intervals
import Mathlib.Data.Nat.Squarefree

/-! Concrete prime rows in the first, middle and infinite ranges. -/

noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset

inductive Window where
  | first | quadratic | triangular | tail
  deriving DecidableEq

variable {N m t p : ℕ} {z y : ℝ} {w : Window}

/-- The first interval discards primes through 53.
Only the unweighted infinite range initially allows a unit complement. -/
def rows (w : Window) (N : ℕ) (z : ℝ) : Finset ℕ :=
  (range N).filter fun t => t.Prime ∧ t.Coprime N ∧
    (w = .first → 53 < t) ∧ (w ≠ .tail → 1 < N-t) ∧
    ∀ p ∈ (N-t).primeFactors, z < (p : ℝ)

theorem mem_rows : t ∈ rows w N z ↔ t < N ∧ t.Prime ∧ t.Coprime N ∧
    (w = .first → 53 < t) ∧ (w ≠ .tail → 1 < N-t) ∧
    ∀ p ∈ (N-t).primeFactors, z < (p : ℝ) := by
  simp only [rows, mem_filter, mem_range]

def weight (w : Window) (N t : ℕ) : ℝ :=
  match w with
  | .first | .quadratic => Real.log t * ((t : ℝ)/N) * (1 - (t : ℝ)/N)
  | .triangular => Real.log t * (1 - (t : ℝ)/N)
  | .tail => 1

theorem weight_nonneg (h : t ∈ rows w N z) : 0 ≤ weight w N t := by
  obtain ⟨ht, hp, -⟩ := mem_rows.mp h
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ t)
  have hu : 0 ≤ 1 - (t : ℝ)/N := sub_nonneg.mpr
    ((div_le_one hn).mpr (by exact_mod_cast ht.le))
  cases w <;> simp only [weight] <;> positivity

def outer (N : ℕ) (z : ℝ) :=
  (range N).filter fun p : ℕ => p.Prime ∧ z < (p : ℝ)

def band (N : ℕ) (z y : ℝ) :=
  (outer N z).filter fun p : ℕ => (p : ℝ) ≤ y

def hits (s : Finset ℕ) (d : ℕ → ℕ) (m : ℕ) :=
  (s.filter fun p : ℕ => d p ∣ m).card

def sq (p : ℕ) := p^2

def ordinary (w : Window) (N : ℕ) (z y : ℝ) (m : ℕ) :=
  hits (band N z y) id m +
    match w with
    | .first => hits (band N z y) sq m + 2 * hits (outer N y) sq m
    | .quadratic | .triangular => 2 * hits (outer N z) sq m
    | .tail => 0

def triples (y : ℝ) (m : ℕ) : ℕ :=
  if Squarefree m ∧ m.primeFactorsList.length = 3
    then 2 - medium y m.primeFactorsList else 0

def loss (w : Window) (m : ℕ) : ℕ :=
  if w = .tail ∧ (m = 1 ∨ ¬ Squarefree m) then 2 else 0

def extra (w : Window) (y : ℝ) (m : ℕ) := triples y m + loss w m

private theorem card_medium (l : List ℕ) (hl : l.Nodup) :
    (l.toFinset.filter fun p : ℕ => (p : ℝ) ≤ y).card = medium y l := by
  induction l with
  | nil => simp [medium]
  | cons p l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hl
    have hn' : p ∉ l.toFinset.filter (fun q : ℕ => (q : ℝ) ≤ y) := by simp [hn]
    by_cases hp : (p : ℝ) ≤ y
    · simp only [List.toFinset_cons, filter_insert, hp, ite_true, card_insert_of_notMem hn',
        medium, ih hl]
    · simp only [List.toFinset_cons, filter_insert, hp, ite_false, medium, ih hl]

theorem count_medium (h : t ∈ rows w N z) (hs : Squarefree (N-t)) :
    hits (band N z y) id (N-t) = medium y (N-t).primeFactorsList := by
  obtain ⟨ht, hp, _, _, _, hr⟩ := mem_rows.mp h
  rw [← card_medium _ hs.nodup_primeFactorsList, Nat.toFinset_factors]
  unfold hits
  congr 1
  ext p
  simp only [band, outer, mem_filter, mem_range, id_eq]
  constructor
  · rintro ⟨⟨⟨-, hq, -⟩, hy⟩, hd⟩
    exact ⟨hq.mem_primeFactors hd (by omega), hy⟩
  · rintro ⟨hm, hy⟩
    have hp' := hp.pos
    exact ⟨⟨⟨lt_of_le_of_lt (Nat.le_of_mem_primeFactors hm) (by omega),
      Nat.prime_of_mem_primeFactors hm, hr p hm⟩, hy⟩, Nat.dvd_of_mem_primeFactors hm⟩

private theorem hit_pos {s : Finset ℕ} {d : ℕ → ℕ} (hp : p ∈ s) (hd : d p ∣ m) :
    0 < hits s d m := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩

theorem repeated (h : t ∈ rows w N z) (hs : ¬ Squarefree (N-t)) :
    2 ≤ ordinary w N z y (N-t) + extra w y (N-t) := by
  obtain ⟨ht, hp, _, _, _, hr⟩ := mem_rows.mp h
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hq, hd⟩ := hs
  have hm := hq.mem_primeFactors (dvd_trans (dvd_mul_right p p) hd) (by omega : N-t ≠ 0)
  have ht' := hp.pos
  have hlt : p < N := lt_of_le_of_lt (Nat.le_of_mem_primeFactors hm) (by omega)
  have ho : p ∈ outer N z := mem_filter.mpr ⟨mem_range.mpr hlt, hq, hr p hm⟩
  have hs : sq p ∣ N-t := by simpa [sq, pow_two] using hd
  have h1 := hit_pos ho hs
  unfold ordinary extra loss
  cases w with
  | first =>
    by_cases hy : (p : ℝ) ≤ y
    · have hb : p ∈ band N z y := mem_filter.mpr ⟨ho, hy⟩
      have h2 := hit_pos hb hs
      have h3 := hit_pos (d := id) hb (Nat.dvd_of_mem_primeFactors hm)
      simp only
      omega
    · have h2 := hit_pos (show p ∈ outer N y from
        mem_filter.mpr ⟨mem_range.mpr hlt, hq, not_le.mp hy⟩) hs
      simp only
      omega
  | quadratic | triangular => simp only; omega
  | tail =>
    have bad : ¬ Squarefree (N-t) :=
      fun hsf => Nat.squarefree_iff_prime_squarefree.mp hsf p hq hd
    simp [bad]
    omega

theorem admissible (h : t ∈ rows w N z)
    (hl : ordinary w N z y (N-t) + extra w y (N-t) < 2) :
    1 < N-t ∧ Squarefree (N-t) ∧
      medium y (N-t).primeFactorsList ≤ ordinary w N z y (N-t) := by
  have hs : Squarefree (N-t) := by
    by_contra hc
    exact hl.not_ge (repeated h hc)
  refine ⟨?_, hs, ?_⟩
  · by_cases hw : w = .tail
    · have h1 : N-t ≠ 1 := by
        intro h1
        simp [extra, loss, hw, h1] at hl
        omega
      have := (mem_rows.mp h).1
      omega
    · exact (mem_rows.mp h).2.2.2.2.1 hw
  · rw [← count_medium h hs]
    exact Nat.le_add_right _ _

theorem three (h : t ∈ rows w N z) (h3 : (N-t).primeFactorsList.length = 3) :
    2 ≤ ordinary w N z y (N-t) + extra w y (N-t) := by
  by_contra! hbad
  obtain ⟨-, hs, hc⟩ := admissible h hbad
  rw [extra, triples, ite_eq_left ⟨hs,h3⟩] at hbad
  omega

def sample (w : Window) (N : ℕ) (z y : ℝ)
    (cutoffs : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3) : Sample N where
  rows := rows w N z
  wt := weight w N
  ordinary := fun t => ordinary w N z y (N-t)
  extra := fun t => extra w y (N-t)
  primes := fun _ ht => ⟨(mem_rows.mp ht).2.1, (mem_rows.mp ht).1⟩
  wt_nonneg := fun _ ht => weight_nonneg ht
  z := z
  y := y
  cutoffs := cutoffs
  rough := by
    intro t ht
    obtain ⟨h, _, _, _, hn, hr⟩ := mem_rows.mp ht
    by_cases hm : 1 < N-t
    · exact Or.inr ⟨hm, fun p hp => (hr p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)).le⟩
    · have hw : w = .tail := by by_contra h'; exact hm (hn h')
      have he : N-t = 1 := by omega
      left
      simp [extra, loss, hw, he]
  marked := fun _ ht h => (admissible ht h).2.2
  triples := fun _ ht => three ht

/-- The remaining weight is carried by a prime or two distinct primes.
The two variables in the final product are unordered. -/
def good (m : ℕ) := Partner m ∧ Squarefree m

theorem positive_row (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3)
    (h : t ∈ rows w N z) (hl : ordinary w N z y (N-t) + extra w y (N-t) < 2) :
    good (N-t) := by
  obtain ⟨hm, hs, hd⟩ := admissible h hl
  obtain ⟨ht, hp, _, _, _, hr⟩ := mem_rows.mp h
  refine ⟨(partner_iff_length hm).mpr ?_, hs⟩
  have h3 : (N-t).primeFactorsList.length ≠ 3 := fun he => hl.not_ge (three h he)
  by_contra! hx
  have ht' := hp.pos
  have hm' : ((N-t : ℕ) : ℝ) < z*y^3 :=
    lt_of_lt_of_le (by exact_mod_cast (show N-t < N by omega)) hc.2.2
  have h4 := four_factors hc.1 hc.2.1 hm hm'
    (fun p hp => (hr p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)).le)
    (by omega)
  omega

open scoped Classical in
def representationWeight (w : Window) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ rows w N z, if good (N-t) then weight w N t else 0

theorem quantitative (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3) :
    (sample w N z y hc).mass - (sample w N z y hc).debit -
      (sample w N z y hc).charge ≤ representationWeight w N z := by
  classical
  simp only [Sample.mass, Sample.debit, Sample.charge, representationWeight, sample,
    ← sum_sub_distrib]
  refine sum_le_sum fun t ht => ?_
  have h := weight_nonneg ht
  split
  · exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  · rename_i hbad
    have h2 : 2 ≤ ordinary w N z y (N-t) + extra w y (N-t) :=
      le_of_not_gt fun hx => hbad (positive_row hc ht hx)
    have he : (2 : ℝ) ≤ (ordinary w N z y (N-t) : ℝ) + extra w y (N-t) := by
      exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left he h]

def S (w : Window) (N : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ t ∈ rows w N z, if d ∣ N-t then weight w N t else 0

/-- Sum of the actual terms indexed by prime moduli or prime squares. -/
def debit (w : Window) (N : ℕ) (z y : ℝ) : ℝ :=
  (∑ q ∈ band N z y, S w N z q) / 2 +
    match w with
    | .first => (∑ q ∈ band N z y, S w N z (sq q)) / 2 +
        ∑ q ∈ outer N y, S w N z (sq q)
    | .quadratic | .triangular => ∑ q ∈ outer N z, S w N z (sq q)
    | .tail => 0

def tripleWeight (w : Window) (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ t ∈ rows w N z, weight w N t * triples y (N-t) / 2

/-- The unit complement and nonsquarefree rows cost one each in the
unweighted range. In the other ranges the square charges are in the debit. -/
def exceptions (N : ℕ) (z : ℝ) : ℕ :=
  ((rows .tail N z).filter (fun t => N-t = 1 ∨ ¬ Squarefree (N-t))).card

def correction (w : Window) (N : ℕ) (z y : ℝ) : ℝ :=
  tripleWeight w N z y + if w = .tail then (exceptions N z : ℝ) else 0

theorem sum_S (w : Window) (N : ℕ) (z : ℝ) (s : Finset ℕ) (d : ℕ → ℕ) :
    (∑ q ∈ s, S w N z (d q)) =
    ∑ t ∈ rows w N z, weight w N t * hits s d (N-t) := by
  unfold S hits
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole, mul_sum]
  simp

variable (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3)

theorem mass_eq : (sample w N z y hc).mass = S w N z 1 := by
  simp [sample, Sample.mass, S]

theorem debit_eq : (sample w N z y hc).debit = debit w N z y := by
  have h1 := sum_S w N z (band N z y) id
  simp only [id_eq] at h1
  unfold Sample.debit debit
  rw [h1]
  cases w <;>
    simp only [sample, ordinary, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      sum_S, add_zero, div_eq_mul_inv, sum_mul, ← sum_add_distrib] <;>
    refine sum_congr rfl (fun t _ => ?_) <;> ring

theorem charge_eq : (sample w N z y hc).charge = correction w N z y := by
  simp only [sample, Sample.charge, correction, extra, Nat.cast_add, mul_add, add_div,
    sum_add_distrib, tripleWeight]
  congr 1
  by_cases h : w = .tail
  · subst w
    unfold exceptions
    rw [ite_eq_left rfl, ← sum_boole]
    refine sum_congr rfl fun t _ => ?_
    simp only [weight, loss, true_and, one_mul]
    split <;> norm_num
  · simp [loss, h]

theorem comparison (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3) :
    S w N z 1 - debit w N z y - correction w N z y ≤ representationWeight w N z := by
  simpa only [mass_eq, debit_eq, charge_eq] using quantitative (w := w) hc

theorem good_imp (h : good m) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q*r := by
  obtain ⟨hp | ⟨q,r,hq,hr,hm⟩, hs⟩ := h
  · exact Or.inl hp
  · refine Or.inr ⟨q,r,hq,hr,?_,hm⟩
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hs q hq (dvd_of_eq hm.symm)

theorem exists_good (h : 0 < representationWeight w N z) :
    ∃ t ∈ rows w N z, good (N-t) := by
  classical
  by_contra! hn
  have hz : representationWeight w N z = 0 :=
    sum_eq_zero fun t ht => ite_eq_right (hn t ht)
  exact h.ne hz.symm

end SpectralChen.Intervals.Rows
