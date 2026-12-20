import Second.Rows.Density
import SpectralChen.Samples.GlobalLocalTwist
import SpectralChen.Prime.GlobalPrimeHits

/-! Each active primitive bit is an equal absolute-mass packet of all
nonprincipal characters modulo its prime. Multiplying the genuine bit
eigenvalues is justified by the exact character tensor identities. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local

def arithmeticEig (N p t : ℕ) : ℝ :=
  if p ∣ N-t then -1 else ((p:ℝ)-2)⁻¹

def multiplyEig (N p : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ := f t * arithmeticEig N p t

theorem arithmeticEig_packet {N p d : ℕ} [NeZero p] [NeZero d]
    {f : ℕ → ℝ} (hp : p.Prime) (hp3 : 3 ≤ p) (hN : N.Coprime p)
    (hs : Support N (p*d) f) (χ : DirichletCharacter ℂ d) :
    transform N (multiplyEig N p f) χ =
      -(other N f p χ) / ((p:ℂ)-2) := by
  have hφr : (p.totient:ℝ) = (p:ℝ)-1 := by
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hφ : (p.totient:ℂ) = (p:ℂ)-1 := by exact_mod_cast hφr
  have hdenr : (p:ℝ)-2 ≠ 0 := by
    have : (3:ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hden : (p:ℂ)-2 ≠ 0 := by exact_mod_cast hdenr
  have he := modes hs hN χ
  have hrewrite : transform N (multiplyEig N p f) χ =
    (transform N f χ - (p.totient:ℂ)*(transform N f χ - transform N (off N p f) χ))/((p:ℂ)-2) := by
    unfold transform multiplyEig arithmeticEig off
    rw [← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [hφ]
    by_cases h : p ∣ N-t
    · simp only [h,ite_true,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero,
        zero_mul]
      field_simp [hden]
      <;> ring
    · simp only [h,ite_false,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,
        Complex.ofReal_natCast,Complex.ofReal_ofNat]
      field_simp [hden]
      <;> ring
  rw [hrewrite,← he]
  ring

/-- The packet has total absolute coefficient mass one. The principal
part vanishes exactly, with every mode kept at its actual modulus. -/
theorem eig_band {N p d : ℕ} [NeZero p] [NeZero d] {f : ℕ → ℝ} {M e : ℝ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hN : N.Coprime p)
    (hc : p.Coprime d) (hs : Support N (p*d) f) (hb : Band N (p*d) f M e) :
    Band N d (multiplyEig N p f) 0 e := by
  intro χ
  simp only [ite_self,Complex.ofReal_zero,sub_zero]
  rw [arithmeticEig_packet hp hp3 hN hs χ,norm_div,norm_neg]
  have hden : (0:ℝ) < (p:ℝ)-2 := by
    have : (3:ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hr : ‖(p:ℂ)-2‖ = (p:ℝ)-2 := by
    rw [← Complex.ofReal_natCast,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden]
  rw [hr]
  apply (div_le_iff₀ hden).2
  have he := hb.nonprincipal hc χ
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at he
  linarith only [he]

theorem eig_support {N p d : ℕ} {f : ℕ → ℝ} (h : Support N (p*d) f) :
    Support N d (multiplyEig N p f) := by
  intro t ht hne
  have hf : f t ≠ 0 := by
    intro he
    apply hne
    simp [multiplyEig,he]
  exact (Nat.coprime_mul_iff_right.mp (h t ht hf)).2

/-- Recursively applying the exact mode identity proves a complete
nonprincipal character product bound. The operation is on the observable
weight, without removing any occurrence of a residue class. -/
theorem list_eig_band {N : ℕ} {P : List ℕ} {f : ℕ → ℝ} {M e : ℝ}
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N) (hnd : P.Nodup)
    (hS : Support N P.prod f) (hB : Band N P.prod f M e) :
    |(∑ t ∈ range N, f t * (P.map fun p => arithmeticEig N p t).prod) -
      (if P = [] then M else 0)| ≤ e := by
  induction P generalizing f M with
  | nil =>
    have h := hB (1 : DirichletCharacter ℂ 1)
    simp only [List.prod_nil] at hB hS
    have he : transform N f (1 : DirichletCharacter ℂ 1) = ((∑ t ∈ range N, f t):ℝ) := by
      unfold transform
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro t ht
      by_cases hf : f t = 0
      · simp [hf]
      have hu : IsUnit (t : ZMod 1) := (ZMod.isUnit_iff_coprime _ _).2 (hS t (mem_range.mp ht) hf)
      rw [MulChar.one_apply hu,mul_one]
    -- The base character is principal at level one.
    simp only [List.map_nil,List.prod_nil,ite_eq_left rfl,mul_one]
    have h' := hB (1 : DirichletCharacter ℂ 1)
    rw [he,ite_eq_left rfl,← Complex.ofReal_sub,Complex.norm_real] at h'
    exact h'
  | cons p P ih =>
    obtain ⟨hp',hp3,hpN⟩ := hp p List.mem_cons_self
    obtain ⟨hnot,hnd'⟩ := List.nodup_cons.mp hnd
    have hp'P : ∀ q ∈ P, q.Prime ∧ 3 ≤ q ∧ ¬q ∣ N := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hc : p.Coprime P.prod := SpectralChen.Resolvent.head_coprime hp' hnot
      (fun q hq => (hp'P q hq).1)
    have hpos : 0 < P.prod := SpectralChen.Resolvent.list_primes_pos (fun q hq => (hp'P q hq).1)
    letI : NeZero p := ⟨hp'.ne_zero⟩
    letI : NeZero P.prod := ⟨hpos.ne'⟩
    have hS' : Support N (p*P.prod) f := hS
    have hB' : Band N (p*P.prod) f M e := hB
    have hN' := (hp'.coprime_iff_not_dvd.mpr hpN).symm
    have h := ih hp'P hnd' (eig_support hS') (eig_band hp' hp3 hN' hc hS' hB')
    simp only [ite_self,sub_zero] at h
    rw [ite_eq_right (List.cons_ne_nil p P),sub_zero]
    convert h using 1
    congr 1
    apply sum_congr rfl
    intro t ht
    simp only [List.map_cons,List.prod_cons,multiplyEig]
    ring

end Second.Rows

