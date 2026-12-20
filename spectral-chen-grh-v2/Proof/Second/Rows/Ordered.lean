import Second.Rows.Counting
import Mathlib.Data.Finset.Prod

/-! Ordered reflected decompositions. Each order is a distinct ordered
triple of actual prime factors with product equal to the reflected integer. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

def above (m : ℕ) (Z : ℝ) : Finset ℕ := m.primeFactors.filter fun q => Z < Real.log q

def orderedF (m : ℕ) (Z Y : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((above m Z) ×ˢ (bandH m Y).offDiag).filter fun p =>
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.1*p.2.1*p.2.2 = m

def orderedG (m : ℕ) (M Y : ℝ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((bandB m M Y).offDiag ×ˢ bandH m Y).filter fun p =>
    p.1.1*p.1.2*p.2 = m

theorem above_eq {m : ℕ} {Z : ℝ} (hK : K m Z = 0) :
    above m Z = m.primeFactors := by
  have h0 : low m Z = ∅ := card_eq_zero.mp hK
  ext q
  simp only [above,mem_filter, and_iff_left_iff_imp]
  intro hq
  by_contra! hn
  have hh : q ∈ low m Z := mem_filter.mpr ⟨hq,hn⟩
  rw [h0] at hh
  exact notMem_empty q hh

theorem triple_exact {m q r s : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hm : q*r*s = m) :
    Squarefree m ∧ m.primeFactors = {q,r,s} ∧ m.primeFactors.card = 3 := by
  have hm' : m ≠ 0 := hm ▸ (Nat.mul_ne_zero (Nat.mul_ne_zero hq.ne_zero hr.ne_zero) hs.ne_zero)
  have hp : List.Perm [q,r,s] m.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simpa [mul_assoc] using hm
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  have hsf : Squarefree m := (Nat.squarefree_iff_nodup_primeFactorsList hm').2
    (hp.nodup_iff.mp (by simp [hqr,hqs,hrs]))
  have hset : m.primeFactors = {q,r,s} := by
    rw [← Nat.toFinset_factors]
    ext p
    simp only [List.mem_toFinset, List.Perm.mem_iff hp.symm, List.mem_cons, List.not_mem_nil, or_false,
      mem_insert,mem_singleton]
  exact ⟨hsf,hset,by rw [hset]; simp [hqr,hqs,hrs]⟩

theorem factor_triple_product {m q r s : ℕ} (hsf : Squarefree m) (hcard : m.primeFactors.card = 3)
    (hq : q ∈ m.primeFactors) (hr : r ∈ m.primeFactors) (hs : s ∈ m.primeFactors)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    q*r*s = m := by
  have hsub : ({q,r,s}:Finset ℕ) ⊆ m.primeFactors := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hset : ({q,r,s}:Finset ℕ) = m.primeFactors := eq_of_subset_of_card_le hsub
    (by rw [hcard]; simp [hqr,hqs,hrs])
  have hp := Nat.prod_primeFactors_of_squarefree hsf
  rw [← hset, prod_insert (by simp [hqr,hqs]), prod_insert (by simp [hrs]), prod_singleton] at hp
  simpa [mul_assoc] using hp

theorem complement_of_pair {m r s : ℕ} (hcard : m.primeFactors.card = 3)
    (hr : r ∈ m.primeFactors) (hs : s ∈ m.primeFactors) (hrs : r ≠ s) :
    ∃ q ∈ m.primeFactors, q ≠ r ∧ q ≠ s := by
  have hsub : ({r,s}:Finset ℕ) ⊆ m.primeFactors := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> assumption
  have hcard' := card_sdiff_of_subset hsub
  rw [hcard, card_insert_of_notMem (by simp [hrs]), card_singleton] at hcard'
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (m.primeFactors \ {r,s}).card by omega)
  exact ⟨q,by simpa using hq⟩

theorem fOrders_card {m : ℕ} {Z M Y : ℝ} (hZM : Z ≤ M) (hMY : M ≤ Y) :
    (orderedF m Z Y).card = fOrders m Z M Y := by
  classical
  let good := Squarefree m ∧ K m Z = 0 ∧ ellC m Z M + ellB m M Y + ellH m Y = 3
  by_cases hg : good
  · obtain ⟨hsf,hK,h3⟩ := hg
    have hcard : m.primeFactors.card = 3 := by
      have h := factor_partition m hZM hMY
      rw [hK,zero_add,h3] at h
      exact h.symm
    have hle : ellH m Y ≤ 3 := by omega
    have hb : (orderedF m Z Y).card = (bandH m Y).offDiag.card := by
      apply card_bij (fun p _ => p.2)
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        obtain ⟨hpm,hpr,hps,hprod⟩ := mem_filter.mp hp
        obtain ⟨hqm,hqr,hqs,hprod'⟩ := mem_filter.mp hq
        have hH := mem_offDiag.mp (mem_product.mp hpm).2
        have hr := Nat.prime_of_mem_primeFactors (mem_filter.mp hH.1).1
        have hs := Nat.prime_of_mem_primeFactors (mem_filter.mp hH.2.1).1
        rcases p with ⟨a,r,s⟩
        rcases q with ⟨b,r',s'⟩
        simp only at he hprod hprod' hr hs
        cases he
        have hh : a*r*s = b*r*s := hprod.trans hprod'.symm
        have ha : a = b := Nat.eq_of_mul_eq_mul_right hr.pos (Nat.eq_of_mul_eq_mul_right hs.pos hh)
        simp [ha]
      · intro p hp
        obtain ⟨hr,hs,hrs⟩ := mem_offDiag.mp hp
        have hr' := (mem_filter.mp hr).1
        have hs' := (mem_filter.mp hs).1
        obtain ⟨q,hq,hqr,hqs⟩ := complement_of_pair hcard hr' hs' hrs
        have hprod := factor_triple_product hsf hcard hq hr' hs' hqr hqs hrs
        refine ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr ⟨?_,hp⟩,hqr,hqs,hprod⟩,rfl⟩
        simpa [above_eq hK] using hq
    rw [hb, offDiag_card]
    change ellH m Y*ellH m Y-ellH m Y = fOrders m Z M Y
    unfold fOrders
    rw [ite_eq_left ⟨hsf,hK,h3⟩]
    have hh : ellH m Y = 0 ∨ ellH m Y = 1 ∨ ellH m Y = 2 ∨ ellH m Y = 3 := by omega
    rcases hh with hh|hh|hh|hh <;> simp [hh]
  · have he : orderedF m Z Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpm,hqr,hqs,hprod⟩ := mem_filter.mp hp
      obtain ⟨hq,hrhs⟩ := mem_product.mp hpm
      obtain ⟨hr,hs,hrs⟩ := mem_offDiag.mp hrhs
      obtain ⟨hq',hqZ⟩ := mem_filter.mp hq
      obtain ⟨hr',hrY⟩ := mem_filter.mp hr
      obtain ⟨hs',hsY⟩ := mem_filter.mp hs
      obtain ⟨hsf,hset,hcard⟩ := triple_exact (Nat.prime_of_mem_primeFactors hq')
        (Nat.prime_of_mem_primeFactors hr') (Nat.prime_of_mem_primeFactors hs') hqr hqs hrs hprod
      have hK : K m Z = 0 := by
        unfold K low
        rw [hset]
        simp [hqZ, (hZM.trans hMY).trans_lt hrY, (hZM.trans hMY).trans_lt hsY]
      have hpart := factor_partition m hZM hMY
      rw [hK,zero_add,hcard] at hpart
      exact hg ⟨hsf,hK,hpart⟩
    rw [he,card_empty]
    exact (ite_eq_right hg).symm

theorem gOrders_card {m : ℕ} {Z M Y : ℝ} (hZM : Z ≤ M) (hMY : M ≤ Y) :
    (orderedG m M Y).card = gOrders m Z M Y := by
  classical
  let good := Squarefree m ∧ K m Z = 0 ∧ ellC m Z M = 0 ∧ ellB m M Y = 2 ∧ ellH m Y = 1
  by_cases hg : good
  · obtain ⟨hsf,hK,hC,hB,hH⟩ := hg
    have hcard : m.primeFactors.card = 3 := by
      have h := factor_partition m hZM hMY
      rw [hK,hC,hB,hH] at h
      simpa using h.symm
    have hb : orderedG m M Y = (bandB m M Y).offDiag ×ˢ bandH m Y := by
      apply filter_eq_self.mpr
      intro p hp
      obtain ⟨hqr,hs⟩ := mem_product.mp hp
      obtain ⟨hq,hr,hne⟩ := mem_offDiag.mp hqr
      obtain ⟨hq',_,hqY⟩ := mem_filter.mp hq
      obtain ⟨hr',_,hrY⟩ := mem_filter.mp hr
      obtain ⟨hs',hsY⟩ := mem_filter.mp hs
      exact factor_triple_product hsf hcard hq' hr' hs' hne
        (by intro he; rw [he] at hqY; exact hsY.not_ge hqY)
        (by intro he; rw [he] at hrY; exact hsY.not_ge hrY)
    rw [hb, card_product,offDiag_card]
    change (ellB m M Y*ellB m M Y-ellB m M Y)*ellH m Y = _
    rw [hB,hH]
    simp [gOrders,hsf,hK,hC,hB,hH]
  · have he : orderedG m M Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpm,hprod⟩ := mem_filter.mp hp
      obtain ⟨hqr,hs⟩ := mem_product.mp hpm
      obtain ⟨hq,hr,hne⟩ := mem_offDiag.mp hqr
      obtain ⟨hq',hqM,hqY⟩ := mem_filter.mp hq
      obtain ⟨hr',hrM,hrY⟩ := mem_filter.mp hr
      obtain ⟨hs',hsY⟩ := mem_filter.mp hs
      have hqs : p.1.1 ≠ p.2 := by intro he; rw [he] at hqY; exact hsY.not_ge hqY
      have hrs : p.1.2 ≠ p.2 := by intro he; rw [he] at hrY; exact hsY.not_ge hrY
      obtain ⟨hsf,hset,hcard⟩ := triple_exact (Nat.prime_of_mem_primeFactors hq')
        (Nat.prime_of_mem_primeFactors hr') (Nat.prime_of_mem_primeFactors hs') hne hqs hrs hprod
      have hK : K m Z = 0 := by
        unfold K low
        rw [hset]
        simp [hZM.trans_lt hqM, hZM.trans_lt hrM, (hZM.trans hMY).trans_lt hsY]
      have hC : ellC m Z M = 0 := by
        unfold ellC bandC
        rw [hset]
        simp [hqM,hrM,hMY.trans_lt hsY]
      have hB : ellB m M Y = 2 := by
        unfold ellB bandB
        rw [hset]
        have hn : ¬ (M < Real.log ↑p.2 ∧ Real.log ↑p.2 ≤ Y) := fun h => hsY.not_ge h.2
        simp only [filter_insert, hqM,hqY,hrM,hrY,true_and,ite_true,filter_singleton,hn,ite_false]
        simp [hne]
      have hH : ellH m Y = 1 := by
        unfold ellH bandH
        rw [hset]
        simp only [filter_insert,not_lt.mpr hqY,not_lt.mpr hrY,ite_false,filter_singleton,hsY,ite_true]
        simp
      exact hg ⟨hsf,hK,hC,hB,hH⟩
    rw [he,card_empty]
    exact (ite_eq_right hg).symm

namespace Cell
variable {N : ℕ} (c : Cell N)

theorem F₃_ordered :
    c.F₃ = (∑ t ∈ sample N, ∑ p ∈ orderedF (N-t) c.Z c.Y, reflectedWeight N t c.b/4)/c.Bstar := by
  unfold F₃
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [← fOrders_card c.Z_le_M c.M_le_Y]
  simp [sum_const,nsmul_eq_mul,mul_comm]

theorem G₃_ordered :
    c.G₃ = (∑ t ∈ sample N, ∑ p ∈ orderedG (N-t) c.M c.Y, reflectedWeight N t c.b/6)/c.Bstar := by
  unfold G₃
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [← gOrders_card c.Z_le_M c.M_le_Y]
  simp [sum_const,nsmul_eq_mul,mul_comm]

end Cell
end Second.Rows

