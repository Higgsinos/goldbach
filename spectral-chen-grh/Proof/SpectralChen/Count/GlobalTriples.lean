import SpectralChen.Count.GlobalCoverage

/-! Identifying the triple charges with unordered prime products.
Strictness at the tail cutoffs is automatic on coprime rows. -/

noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset
open scoped Classical

variable {m q r s N t : ℕ} {y z : ℝ} {w : Window}

def OrderedTriple (m q r s : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ s.Prime ∧ q < r ∧ r < s ∧ m = q*r*s

theorem OrderedTriple.factors (h : OrderedTriple m q r s) :
    m.primeFactorsList = [q,r,s] := by
  obtain ⟨hq,hr,hs,hqr,hrs,he⟩ := h
  have hp : List.Perm [q,r,s] m.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simp [he,mul_assoc]
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  exact (hp.eq_of_pairwise'
    (by simp [hqr.le, hrs.le, (hqr.trans hrs).le])
    (Nat.primeFactorsList_sorted m).pairwise).symm

theorem triple_iff :
    Squarefree m ∧ m.primeFactorsList.length = 3 ↔ ∃ q r s, OrderedTriple m q r s := by
  constructor
  · rintro ⟨hs,h3⟩
    obtain ⟨q,r,s,he⟩ : ∃ q r s, m.primeFactorsList = [q,r,s] := by
      generalize m.primeFactorsList = l at *
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | l⟩⟩⟩ <;> simp_all
    have hsort := ((Nat.primeFactorsList_sorted m).sortedLT_of_nodup
      hs.nodup_primeFactorsList).pairwise
    rw [he] at hsort
    simp at hsort
    exact ⟨q,r,s, Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he]), by tauto, by tauto,
      by simpa [he,mul_assoc] using (Nat.prod_primeFactorsList hs.ne_zero).symm⟩
  · rintro ⟨q,r,s,h⟩
    have he := h.factors
    have hm : m ≠ 0 := by rintro rfl; simp at he
    obtain ⟨-, -, -, hqr, hrs, -⟩ := h
    rw [Nat.squarefree_iff_nodup_primeFactorsList hm, he]
    simp [hqr.ne, hrs.ne, (hqr.trans hrs).ne]

def NoMedium (m : ℕ) (y : ℝ) : Prop :=
  ∃ q r s, OrderedTriple m q r s ∧ y < q

def OneMedium (m : ℕ) (y : ℝ) : Prop :=
  ∃ q r s, OrderedTriple m q r s ∧ (q : ℝ) ≤ y ∧ y < r

private theorem medium_three (h : OrderedTriple m q r s) (y : ℝ) :
    (medium y m.primeFactorsList = 0 ↔ y < q) ∧
    (medium y m.primeFactorsList = 1 ↔ (q : ℝ) ≤ y ∧ y < r) := by
  rw [h.factors]
  obtain ⟨-, -, -, hqr, hrs, -⟩ := h
  have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
  have hrs' : (r : ℝ) < s := by exact_mod_cast hrs
  by_cases hq : (q : ℝ) ≤ y
  · by_cases hr : (r : ℝ) ≤ y
    · by_cases hs : (s : ℝ) ≤ y <;> simp [medium,hq,hr,hs,not_lt.mpr hq,not_lt.mpr hr]
    · simp [medium, hq, hr, not_lt.mpr hq, not_le.mp hr,
        not_le.mpr ((not_le.mp hr).trans hrs')]
  · simp [medium, hq, not_le.mp hq, not_le.mpr ((not_le.mp hq).trans hqr'),
      not_le.mpr (((not_le.mp hq).trans hqr').trans hrs')]

theorem triples_eq (m : ℕ) (y : ℝ) :
    triples y m = (if NoMedium m y then 2 else 0) + (if OneMedium m y then 1 else 0) := by
  have ha : NoMedium m y ↔
      (Squarefree m ∧ m.primeFactorsList.length = 3) ∧ medium y m.primeFactorsList = 0 := by
    constructor
    · rintro ⟨q,r,s,h,hy⟩
      exact ⟨triple_iff.mpr ⟨q,r,s,h⟩, (medium_three h y).1.mpr hy⟩
    · rintro ⟨hm, hy⟩
      obtain ⟨q,r,s,h⟩ := triple_iff.mp hm
      exact ⟨q,r,s,h,(medium_three h y).1.mp hy⟩
  have hb : OneMedium m y ↔
      (Squarefree m ∧ m.primeFactorsList.length = 3) ∧ medium y m.primeFactorsList = 1 := by
    constructor
    · rintro ⟨q,r,s,h,hy⟩
      exact ⟨triple_iff.mpr ⟨q,r,s,h⟩, (medium_three h y).2.mpr hy⟩
    · rintro ⟨hm, hy⟩
      obtain ⟨q,r,s,h⟩ := triple_iff.mp hm
      exact ⟨q,r,s,h,(medium_three h y).2.mp hy⟩
  by_cases h : Squarefree m ∧ m.primeFactorsList.length = 3
  · simp only [triples,ha,hb,h,true_and,ite_true]
    split_ifs <;> omega
  · simp [triples,ha,hb,h]

/-- Count each reflected product once by using the increasing ordering. -/
def T₀ (w : Window) (N : ℕ) (z y : ℝ) :=
  ∑ t ∈ (rows w N z).filter (fun t => NoMedium (N-t) y), weight w N t

def T₁ (w : Window) (N : ℕ) (z y : ℝ) :=
  ∑ t ∈ (rows w N z).filter (fun t => OneMedium (N-t) y), weight w N t

theorem tripleWeight_eq (w : Window) (N : ℕ) (z y : ℝ) :
    tripleWeight w N z y = T₀ w N z y + T₁ w N z y / 2 := by
  unfold tripleWeight T₀ T₁
  rw [sum_filter,sum_filter, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [triples_eq]
  split_ifs <;> push_cast <;> ring

theorem no_medium_empty (hy : 1 ≤ y) (hn : (N : ℝ) ≤ y^3) :
    T₀ w N z y = 0 := by
  apply sum_eq_zero
  intro t ht
  obtain ⟨h,q,r,s,htr,hq⟩ := mem_filter.mp ht
  obtain ⟨hlt, hp, -⟩ := mem_rows.mp h
  obtain ⟨-, -, -, hqr, hrs, hm⟩ := htr
  have hr : y ≤ (r : ℝ) := hq.le.trans (by exact_mod_cast hqr.le)
  have hs : y ≤ (s : ℝ) := hr.trans (by exact_mod_cast hrs.le)
  have h₀ : 0 ≤ y := le_trans zero_le_one hy
  have h₁ := hp.pos
  have hmn : N-t < N := by omega
  rw [hm] at hmn
  have hm' : (q : ℝ)*r*s < N := by exact_mod_cast hmn
  have hb : y^3 ≤ (q : ℝ)*r*s := by
    rw [show y^3 = y*y*y by ring]
    exact mul_le_mul (mul_le_mul hq.le hr h₀ (by positivity)) hs
      h₀ (by positivity)
  exact (hm'.not_ge (hn.trans hb)).elim

theorem triple_first (hn : 4 ≤ N) (hl : Real.log N ≤ 43) :
    tripleWeight .first N firstZ firstY = T₁ .first N firstZ firstY / 2 := by
  have hh : (N : ℝ) ≤ firstY^3 := by
    simpa [firstY] using (cutoffs_of_log (u := 0) (v := 243/16) hn
      (by norm_num) (by norm_num) (by linarith)).2.2
  rw [tripleWeight_eq, no_medium_empty ((cut_first hn hl).1.trans (cut_first hn hl).2.1) hh,zero_add]

theorem tail_cube (hn : 4 ≤ N) : tailY N ^ 3 = (N : ℝ) := by
  unfold tailY
  rw [← Real.exp_nat_mul, show (↑(3:ℕ) : ℝ)*(Real.log N/3) = Real.log N by norm_num; ring]
  exact Real.exp_log (by exact_mod_cast (show 0 < N by omega))

theorem triple_tail (hn : 4 ≤ N) :
    tripleWeight .tail N (tailZ N) (tailY N) = T₁ .tail N (tailZ N) (tailY N) / 2 := by
  rw [tripleWeight_eq, no_medium_empty ((cut_tail hn).1.trans (cut_tail hn).2.1)
    (tail_cube hn).ge, zero_add]

theorem tail_cutoff_ne (hn : 4 ≤ N) (hc : m.Coprime N)
    (hp : q.Prime) (hd : q ∣ m) :
    (q : ℝ) ≠ tailZ N ∧ (q : ℝ) ≠ tailY N := by
  have hq : ¬ q ∣ N := fun hd' => hp.ne_one ((hc.of_dvd_left hd).eq_one_of_dvd hd')
  constructor
  · intro he
    have e : q^1000 = N^89 := by
      suffices (q : ℝ)^1000 = (N : ℝ)^89 by exact_mod_cast this
      rw [he, tailZ, ← Real.exp_nat_mul,
        show (↑(1000:ℕ) : ℝ)*(0.089 * Real.log N) = (↑(89:ℕ) : ℝ)*Real.log N by norm_num; ring,
        Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < N by omega))]
    apply hq
    apply hp.dvd_of_dvd_pow (n := 89)
    rw [← e]
    exact dvd_pow_self _ (by decide)
  · intro he
    have e : q^3 = N := by
      suffices (q : ℝ)^3 = (N : ℝ) by exact_mod_cast this
      rw [he,tail_cube hn]
    exact hq (e ▸ (dvd_pow_self q (by decide : 3 ≠ 0)))

/-- The reflected prime is in the switched set after removing primes below y.
This statement compares triples without counting the two orders of r and s. -/
theorem switched (hn : 4 ≤ N) (ht : t ∈ rows .tail N (tailZ N))
    (h : OneMedium (N-t) (tailY N)) (hl : tailY N ≤ t) :
    ∃ q r s : ℕ, OrderedTriple (N-t) q r s ∧
      tailZ N < q ∧ (q : ℝ) < tailY N ∧ tailY N < r ∧
      q*r*s < N ∧ (q*r*s).Coprime N ∧
      ∀ p : ℕ, p.Prime → p ∣ N-q*r*s → p ∣ N ∨ tailY N ≤ p := by
  obtain ⟨hlt,hp,hc,_,_,hr⟩ := mem_rows.mp ht
  obtain ⟨q,r,s,htr,hq,hlarge⟩ := h
  refine ⟨q,r,s,htr,?_⟩
  obtain ⟨hq',_,_,_,_,hm⟩ := htr
  have hq'' : q ∣ N-t := by rw [hm,mul_assoc]; exact dvd_mul_right _ _
  have hmc := (Nat.coprime_self_sub_left hlt.le).mpr hc
  have hz := hr _ (hq'.mem_primeFactors hq'' (by omega))
  have hstrict := lt_of_le_of_ne hq (tail_cutoff_ne hn hmc hq' hq'').2
  have hp0 := hp.pos
  refine ⟨hz,hstrict,hlarge,by omega,by rwa [← hm],?_⟩
  intro p hpr hd
  rw [show N-q*r*s=t by omega] at hd
  rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hd]
  exact Or.inr hl

end SpectralChen.Intervals.Rows
