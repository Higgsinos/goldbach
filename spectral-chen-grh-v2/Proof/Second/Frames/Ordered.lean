import Second.Frames.Physical
import SpectralChen.Reflection.GlobalOrderedLattice

/-! The weighted finite frame on the ordered prime triples of the original
arithmetic problem. The test in the row space is the reflected prime. -/

open scoped BigOperators
open Finset Real

namespace Second.Frames
noncomputable section

open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

def reflectedPrime (N U n : ℕ) : ℝ :=
  if (N-n).Prime ∧ U < N-n then 1 else 0

def trueRows (c : Cell) (N U : ℕ) : Finset Triple :=
  (c.sample N).filter fun i => (N-prod i).Prime ∧ U < N-prod i

def maskedWeight (c : Cell) (N K : ℕ) (α : ℝ) (i : Triple) : ℝ :=
  if (N-prod i).Coprime K then c.density N i / (α*((N:ℝ)/6)) else 0

theorem maskedWeight_nonneg (c : Cell) (N K : ℕ) (α : ℝ) (hα : 0 < α)
    (i : Triple) : 0 ≤ maskedWeight c N K α i := by
  unfold maskedWeight
  split_ifs
  · exact div_nonneg (c.density_nonneg N i) (by positivity)
  · rfl

theorem trueRows_coprime (c : Cell) {N K U : ℕ} (hK : 0 < K) (hKU : K ≤ U)
    {i : Triple} (hi : i ∈ trueRows c N U) : (N-prod i).Coprime K := by
  have hh := (mem_filter.mp hi).2
  apply hh.1.coprime_iff_not_dvd.mpr
  intro h
  exact (Nat.not_le_of_gt hh.2) ((Nat.le_of_dvd hK h).trans hKU |>.trans_eq rfl)

theorem reflected_mass (c : Cell) {N K U : ℕ} (hN : 0 < N)
    (hK : 0 < K) (hKU : K ≤ U) {α : ℝ} (hα : 0 < α) :
    c.L N (reflectedPrime N U) =
      (α*((N:ℝ)/6))*trueMass (trueRows c N U) (maskedWeight c N K α) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hαN : 0 < α*((N:ℝ)/6) := by positivity
  unfold trueMass
  rw [mul_sum]
  have he (i : Triple) (hi : i ∈ trueRows c N U) :
      α*((N:ℝ)/6)*maskedWeight c N K α i = c.density N i := by
    rw [maskedWeight, ite_eq_left (trueRows_coprime c hK hKU hi)]
    field_simp [hα.ne', hn.ne']
  rw [sum_congr rfl he]
  unfold trueRows
  rw [sum_filter]
  unfold L reflectedPrime
  apply sum_congr rfl
  intro i hi
  split_ifs <;> ring

theorem one_short_loss {K N U a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hUb : U < b) (hUc : U < c) {d : Finset ℕ} (hd : d ∈ labels K N U) :
    lost d (a*b*c) ↔ a ∈ d := by
  constructor
  · rintro ⟨p,hp,hdiv⟩
    obtain ⟨hpr,_,_,hU⟩ := prime_mem_label hd hp
    have hp' : p ∣ a ∨ p ∣ b ∨ p ∣ c := by
      simpa only [hpr.dvd_mul, or_assoc] using hdiv
    rcases hp' with h|h|h
    · rwa [← (Nat.prime_dvd_prime_iff_eq hpr ha).mp h]
    · exact False.elim ((not_le_of_gt hUb) ((Nat.prime_dvd_prime_iff_eq hpr hb).mp h ▸ hU))
    · exact False.elim ((not_le_of_gt hUc) ((Nat.prime_dvd_prime_iff_eq hpr hc).mp h ▸ hU))
  · intro h
    exact ⟨a,h, dvd_mul_of_dvd_left (dvd_mul_right a b) c⟩

theorem loss_ordered (c : Cell) (N K U : ℕ)
    (hz : 2 ≤ c.z) (hU : (U:ℝ) ≤ exp (c.Y-c.h))
    (i : Triple) (hi : i ∈ c.sample N) :
    (∑ d ∈ (labels K N U).filter (fun d => lost d (prod i)), (colH d)^2) ≤
      columnMass (labels K N U) colH * (1/(c.z-1)) := by
  obtain ⟨hq, hrs⟩ := mem_product.mp hi
  obtain ⟨hr, hs⟩ := mem_product.mp hrs
  obtain ⟨_,hq',hzq,_⟩ := mem_filter.mp hq
  have hr' := (mem_filter.mp hr).2.1
  have hs' := (mem_filter.mp hs).2.1
  have hUr : U < i.2.1 := by exact_mod_cast hU.trans_lt (c.long_gt hr)
  have hUs : U < i.2.2 := by exact_mod_cast hU.trans_lt (c.long_gt hs)
  have hq3 : 3 ≤ i.1 := by
    have h : (2:ℝ) < i.1 := hz.trans_lt hzq
    exact_mod_cast h
  have hfilter : (labels K N U).filter (fun d => lost d (prod i)) =
      (labels K N U).filter (fun d => i.1 ∈ d) := by
    ext d
    simp only [mem_filter]
    exact and_congr_right (fun hd => one_short_loss hq' hr' hs' hUr hUs hd)
  rw [hfilter]
  refine (column_loss_one K N U i.1 hq3).trans ?_
  have hh : 1/((i.1:ℝ)-1) ≤ 1/(c.z-1) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  exact (by
    simpa only [columnMass, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hh (sum_nonneg (s := labels K N U) fun d _ => sq_nonneg (colH d)))

theorem reflected_target (c : Cell) (N U : ℕ) :
    c.Target N U (reflectedPrime N U) := by
  intro t ht hU _
  obtain ⟨hn,hp,_⟩ := mem_rows.mp ht
  unfold reflectedPrime
  rw [Nat.sub_sub_self hn.le]
  rw [ite_eq_left ⟨hp, by exact_mod_cast hU⟩]

/-- Equations (1)–(3) on the ordered sample, with the actual small-group
mask and the true reflected-prime signal. -/
theorem ordered_diagonal_bound (c : Cell) {N K U : ℕ}
    (hN : 4 ≤ N) (hK : 0 < K) (hKU : K ≤ U)
    (hlog : log N ≤ c.b) (hz : 2 ≤ c.z) (hU : (U:ℝ) ≤ exp (c.Y-c.h))
    {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    (A : Finset ℕ → Finset ℕ → ℝ)
    (principal : Finset ℕ → ℝ)
    (hA : ∀ d e, d ∈ labels K N U → e ∈ labels K N U → 0 ≤ A d e)
    (hAs : ∀ d e, A d e = A e d)
    (hP : ∀ d ∈ labels K N U, principal d ≤ M)
    (herr : ∀ d e, d ∈ labels K N U → e ∈ labels K N U →
      |gram (c.sample N) (maskedWeight c N K α)
        (fun d i => column N d (prod i)) d e -
        (if d = e then principal d else 0)| ≤ A d e)
    (hden : 0 < 1-2*(1/(c.z-1))*
      (1+meanPrice (labels K N U) colH (rowPrice (labels K N U) A colH)/M)) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      6*c.b*U/((N:ℝ)*V N c.z) +
      α/V N c.z *
        ((M+meanPrice (labels K N U) colH (rowPrice (labels K N U) A colH)) /
        (columnMass (labels K N U) colH *
          (1-2*(1/(c.z-1))*
            (1+meanPrice (labels K N U) colH (rowPrice (labels K N U) A colH)/M)))) := by
  let J := labels K N U
  let R := c.sample N
  let S := trueRows c N U
  let W := maskedWeight c N K α
  let E := rowPrice J A colH
  have hU' : 1 ≤ U := by omega
  have hs : S ⊆ R := filter_subset _ _
  have hw : ∀ i ∈ R, 0 ≤ W i := fun i _ => maskedWeight_nonneg c N K α hα i
  have hθ : ∀ i ∈ S, (N-prod i).Prime ∧ U < N-prod i := fun _ hi => (mem_filter.mp hi).2
  have hE : ∀ d ∈ J, 0 ≤ E d := fun d hd =>
    rowPrice_nonneg J A colH hA (fun d hd => colH_pos hd) hd
  have hrow : ∀ i ∈ S, (∑ d ∈ J.filter (fun d => lost d (prod i)), (colH d)^2) ≤
      columnMass J colH * (1/(c.z-1)) :=
    fun i hi => loss_ordered c N K U hz hU i (hs hi)
  have hgram := diagonal_gram R J W (fun d i => column N d (prod i))
    A colH principal M hA hAs (fun d hd => colH_pos hd) hP herr
  have hmass := physical_diagonal_bound R S W prod N K U hs hw hθ E M
    (1/(c.z-1)) hM hE hU' hrow hden hgram
  have htarget := c.nonnegative_test hlog (by positivity : 0 ≤ (U:ℝ))
    (F := reflectedPrime N U) (fun n => by unfold reflectedPrime; split_ifs <;> norm_num)
    (reflected_target c N U)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [reflected_mass c (by omega : 0 < N) hK hKU hα] at htarget
  refine (div_le_div_of_nonneg_right htarget (B_pos hN _ _).le).trans ?_
  rw [add_div, B]
  rw [show c.b*(U:ℝ)/((N:ℝ)*V N c.z/6) =
    6*c.b*U/((N:ℝ)*V N c.z) by ring]
  rw [show α*((N:ℝ)/6)*trueMass S W/((N:ℝ)*V N c.z/6) =
    α/V N c.z*trueMass S W by field_simp [hn.ne', (V_pos N c.z).ne']]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hmass
    (div_nonneg hα.le (V_pos N c.z).le)) _

end
end Second.Frames


