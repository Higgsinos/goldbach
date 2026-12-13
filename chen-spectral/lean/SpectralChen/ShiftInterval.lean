import SpectralChen.UnitInterval
import Mathlib.Data.Nat.ModEq

/-!
# A shifted divisor interval

The congruence conditions on the two coordinates give one class by the
Chinese remainder theorem. Translating that class reduces the count to
two ordinary integer quotients, with both endpoints intact.
-/

noncomputable section
namespace SpectralChen.Matrix
open scoped Classical

def quotientInterval (N l : ℕ) := Finset.Ioc ((N-1)/(4*l)) (3*N/(4*l))

lemma count_Ioc {l u : ℕ} (h : l ≤ u) (q : ℕ) :
    count (Finset.Ioc l u) q = ((u/q : ℕ) : ℝ) - ((l/q : ℕ) : ℝ) := by
  have hs : Finset.Ioc l u = Finset.Ioc 0 u \ Finset.Ioc 0 l := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_sdiff]
    omega
  have ht : (Finset.Ioc 0 l).filter (q ∣ ·) ⊆ (Finset.Ioc 0 u).filter (q ∣ ·) := by
    intro n hn
    simp only [Finset.mem_Ioc,Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  have hx : ((Finset.Ioc 0 u \ Finset.Ioc 0 l).filter (q ∣ ·)) =
      (Finset.Ioc 0 u).filter (q ∣ ·) \ (Finset.Ioc 0 l).filter (q ∣ ·) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [count,hs,hx,Finset.card_sdiff_of_subset ht,Nat.cast_sub (Finset.card_le_card ht),
    Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]

theorem quotient_count (N l d : ℕ) :
    count (quotientInterval N l) d = count (interval N) (l*d) := by
  have h : (N-1)/(4*l) ≤ (3*N)/(4*l) := Nat.div_le_div_right (by omega)
  rw [quotientInterval,count_Ioc h,raw_count,Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,mul_assoc]

lemma translate_count (N v k : ℕ) :
    (∑ m ∈ interval N, if k ∣ m+v then (1:ℝ) else 0) =
      count (Finset.Ioc ((N-1)/4 + v) (3*N/4 + v)) k := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,count]
  congr 1
  refine Finset.card_bij' (fun m _ => m+v) (fun n _ => n-v) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, interval,Finset.mem_Ioc] at hm ⊢
    exact ⟨⟨by omega,by omega⟩,hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter,interval,Finset.mem_Ioc] at hn ⊢
    rw [Nat.sub_add_cancel (by omega : v ≤ n)]
    exact ⟨⟨by omega,by omega⟩,hn.2⟩
  · exact fun m _ => Nat.add_sub_cancel _ _
  · intro n hn
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    omega

lemma translate_error {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (v : ℕ) :
    |(∑ m ∈ interval N, if k ∣ m+v then (1:ℝ) else 0) -
       (N:ℝ)/(2*k)| ≤ 4 := by
  rw [translate_count,count_Ioc (by omega)]
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  obtain ⟨hu,hu'⟩ := floor_bounds (3*N/4+v) hk
  obtain ⟨hl,hl'⟩ := floor_bounds ((N-1)/4+v) hk
  obtain ⟨hu₀,hu₁⟩ := floor_bounds (3*N) (by decide : 0 < 4)
  obtain ⟨hl₀,hl₁⟩ := floor_bounds (N-1) (by decide : 0 < 4)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hN,Nat.cast_one]
    at hu hu' hl hl' hu₀ hu₁ hl₀ hl₁
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem chinese_pair {N l q : ℕ} (hl : 0 < l) (hq : 0 < q) (hc : l.Coprime q) :
    ∃ v : ℕ, ∀ m ∈ interval N, (l ∣ m ∧ q ∣ N-m ↔ l*q ∣ m+v) := by
  let a := Nat.chineseRemainder hc 0 N
  have ha : (a:ℕ) < l*q := Nat.chineseRemainder_lt_mul hc 0 N hl.ne' hq.ne'
  let v := l*q-(a:ℕ)
  have hz : (a:ℕ)+v ≡ 0 [MOD l*q] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show (a:ℕ)+v = l*q by unfold v; omega])
  refine ⟨v,fun m hm => ?_⟩
  have ht : m ≤ N := by
    have := (Finset.mem_Ioc.mp hm).2
    omega
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_iff_dvd' ht, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact ((Nat.chineseRemainder_modEq_unique hc h.1 h.2).add_right v).trans hz
  · intro h
    have hma : m ≡ (a:ℕ) [MOD l*q] := Nat.ModEq.add_right_cancel' v (h.trans hz.symm)
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hma
    exact ⟨h₁.trans a.prop.1,h₂.trans a.prop.2⟩

def rawPair (N l q : ℕ) : ℝ :=
  ∑ m ∈ interval N, if l ∣ m ∧ q ∣ N-m then (1:ℝ) else 0

theorem rawPair_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hc : l.Coprime q) : |rawPair N l q - (N:ℝ)/(2*(l*q:ℕ))| ≤ 4 := by
  obtain ⟨v,hv⟩ := chinese_pair (N := N) hl hq hc
  have he : rawPair N l q = ∑ m ∈ interval N, if l*q ∣ m+v then (1:ℝ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [hv m hm]
  rw [he]
  exact translate_error hN (Nat.mul_pos hl hq) v

end SpectralChen.Matrix
