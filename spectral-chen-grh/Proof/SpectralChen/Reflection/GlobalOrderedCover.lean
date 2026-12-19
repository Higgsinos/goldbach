import SpectralChen.Reflection.GlobalOrderedWindow

/-! The full two- and six-element sets of admissible orders in (T1). -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real

variable (c : Cell) {N t q r s : ℕ}

def Covers (N t : ℕ) (i : Triple) : Prop :=
  i ∈ c.sample N ∧ prod i = N-t ∧ c.G (log i.2.1) = 1 ∧ c.G (log i.2.2) = 1

theorem cover (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hprod : N-t = q*r*s) (hrl : c.y < r) (hsl : c.y < s) :
    c.Covers N t (q,r,s) := by
  obtain ⟨hlt, hp, hc, _, _, hz⟩ := mem_rows.mp ht
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  have hdiv : q ∣ N-t := by rw [hprod,mul_assoc]; exact dvd_mul_right _ _
  have hcop := ((Nat.coprime_self_sub_left hlt.le).mpr hc).of_dvd_left hdiv
  have hn : ¬ q ∣ N := fun h => hq.ne_one (hcop.eq_one_of_dvd h)
  have hqz := hz q (hq.mem_primeFactors hdiv (by omega))
  have hZ := (lt_log_iff_exp_lt hq0).mpr hqz
  have hR := (lt_log_iff_exp_lt hr0).mpr hrl
  have hS := (lt_log_iff_exp_lt hs0).mpr hsl
  have hub : log q + log r + log s ≤ c.b := by
    rw [← log_mul hq0.ne' hr0.ne', ← log_mul (by positivity) hs0.ne']
    refine (log_le_log (by positivity) ?_).trans hl
    exact_mod_cast (show q*r*s ≤ N by omega)
  have hQ : q ≤ c.Q := Nat.le_floor ((log_le_iff_le_exp hq0).mp (by linarith))
  have hqr := c.long_plateau hr hR.le (by unfold U; linarith)
  have hqs := c.long_plateau hs hS.le (by unfold U; linarith)
  exact ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hQ),hq,hqz,hn⟩,
    mem_product.mpr ⟨hqr.1,hqs.1⟩⟩,hprod.symm,hqr.2,hqs.2⟩

def pair (q r s : ℕ) : Finset Triple := {(q,r,s),(q,s,r)}

def six (q r s : ℕ) := pair q r s ∪ pair r q s ∪ pair s q r

theorem pair_card (hrs : r < s) (q : ℕ) : (pair q r s).card = 2 := by
  simp [pair, hrs.ne]

theorem six_card (hqr : q < r) (hrs : r < s) : (six q r s).card = 6 := by
  simp [six, pair, hqr.ne, hrs.ne, (hqr.trans hrs).ne, Ne.symm hqr.ne, Ne.symm hrs.ne,
    Ne.symm (hqr.trans hrs).ne]

theorem pair_cover (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : N-t = q*r*s) (hrl : c.y < r) (hsl : c.y < s) :
    ∀ i ∈ pair q r s, c.Covers N t i := by
  intro i hi
  simp only [pair,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact c.cover hl ht hq hr hs he hrl hsl
  exact c.cover hl ht hq hs hr (by rw [he]; ac_rfl) hsl hrl

theorem two_orders (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (h : OneMedium (N-t) c.y) :
    ∃ I : Finset Triple, I.card = 2 ∧ ∀ i ∈ I, c.Covers N t i := by
  obtain ⟨q,r,s,⟨hq,hr,hs,_,hrs,he⟩,_,hrl⟩ := h
  exact ⟨pair q r s,pair_card hrs _,c.pair_cover hl ht hq hr hs he hrl
    (hrl.trans (by exact_mod_cast hrs))⟩

theorem six_orders (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (h : NoMedium (N-t) c.y) :
    ∃ I : Finset Triple, I.card = 6 ∧ ∀ i ∈ I, c.Covers N t i := by
  obtain ⟨q,r,s,⟨hq,hr,hs,hqr,hrs,he⟩,hql⟩ := h
  have hrl : c.y < r := hql.trans (by exact_mod_cast hqr)
  have hsl : c.y < s := hrl.trans (by exact_mod_cast hrs)
  refine ⟨six q r s,six_card hqr hrs,?_⟩
  intro i hi
  simp only [six,mem_union] at hi
  rcases hi with (hi | hi) | hi
  · exact c.pair_cover hl ht hq hr hs he hrl hsl i hi
  · exact c.pair_cover hl ht hr hq hs (by rw [he]; ac_rfl) hql hsl i hi
  exact c.pair_cover hl ht hs hq hr (by rw [he]; ac_rfl) hql hrl i hi

theorem exclusive {n : ℕ} (h : NoMedium n c.y) : ¬ OneMedium n c.y := by
  obtain ⟨q,r,s,ho,hy⟩ := h
  rintro ⟨a,b,d,ho',ha,_⟩
  have he := ho.factors.symm.trans ho'.factors
  simp at he
  exact hy.not_ge (he.1.symm ▸ ha)

end SpectralChen.Intervals.Rows.Ordered.Cell
