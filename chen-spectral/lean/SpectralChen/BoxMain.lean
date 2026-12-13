import SpectralChen.BoxLow
import SpectralChen.BoxOmitted

/-!
# The two distinguished coefficients

One primitive index is shared by all moduli divisible by its conductor.
The coefficient at this index is evaluated once on the complete box.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate

variable {N Q q r : ℕ}

def phaseSum (N h : ℕ) (f : ℕ → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  conj (χ N) * sample N h f r χ

def selected (S : Star N Q) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  r = 1 ∨ (⟨r,χ⟩ : PrimitiveIndex) = ⟨S.r,S.ξ⟩

def mainTerm (S : Star N Q) (f : ℕ → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  if selected S r χ then phaseSum N 1 f r χ else 0

def primitiveTotal (q : ℕ) (G : Spectrum) :=
  ∑ r ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars r.val, G r.val ξ

theorem Star.above (S : Star N Q) (hN : 0 < N) : 1 < S.r := by
  rcases S.valid with h|h
  · omega
  · exact h.1

theorem Star.active (S : Star N Q) (hq : 0 < q) (hq' : q ≤ N) (hr : S.r ∣ q) :
    1 < S.r ∧ S.r ≤ Q ∧ S.ξ.IsPrimitive := by
  have := Nat.le_of_dvd hq hr
  exact S.valid.resolve_left (by omega)

theorem primitive_total_point (q s : ℕ) (χ : DirichletCharacter ℂ s) (z : ℂ) :
    primitiveTotal q
      (fun r ξ => if (⟨r,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩ then z else 0) =
      if s ∈ q.divisors ∧ χ.IsPrimitive then z else 0 := by
  unfold primitiveTotal
  by_cases hs : s ∈ q.divisors
  · let i : {r // r ∈ q.divisors} := ⟨s,hs⟩
    rw [sum_eq_single_of_mem i (mem_attach _ _)]
    · change (∑ ξ ∈ primitiveChars s, if (⟨s,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩ then z else 0) = _
      have he (ξ : DirichletCharacter ℂ s) :
          ((⟨s,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩) ↔ ξ = χ := by simp
      simp only [he, sum_ite_eq', primitiveChars,mem_filter,mem_univ,true_and,hs]
    · intro j _ hji
      refine sum_eq_zero fun ξ _ => ite_eq_right (fun he => hji ?_)
      exact Subtype.ext (congrArg Sigma.fst he)
  · rw [ite_eq_right (fun h => hs h.1)]
    refine sum_eq_zero fun j _ => sum_eq_zero fun ξ _ => ite_eq_right (fun he => hs ?_)
    have he' : j.val = s := congrArg Sigma.fst he
    rw [← he']; exact j.property

theorem principal_value (hN : 0 < N) (f : ℕ → ℝ) :
    phaseSum N 1 f 1 (1 : DirichletCharacter ℂ 1) =
      ((∑ i ∈ center N, f i : ℝ):ℂ) := by
  have h (i : ℕ) : (1 : DirichletCharacter ℂ 1) i = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _))
  simp [phaseSum,sample_eq hN,h]

theorem phase_eq (N : ℕ) (f : ℕ → ℝ) {a b : PrimitiveIndex} (h : a = b) :
    phaseSum N 1 f a.1 a.2 = phaseSum N 1 f b.1 b.2 := by rw [h]
theorem main_total (hN : 0 < N) (hq : 0 < q) (hq' : q ≤ N)
    (S : Star N Q) (f : ℕ → ℝ) :
    primitiveTotal q (mainTerm S f) =
      ((∑ i ∈ center N, f i : ℝ):ℂ) +
        if S.r ∣ q then phaseSum N 1 f S.r S.ξ else 0 := by
  let ι : PrimitiveIndex := ⟨1,1⟩
  let σ : PrimitiveIndex := ⟨S.r,S.ξ⟩
  have he (r : ℕ) (χ : DirichletCharacter ℂ r) :
      mainTerm S f r χ =
        (if (⟨r,χ⟩ : PrimitiveIndex) = ι then phaseSum N 1 f 1 1 else 0) +
        (if (⟨r,χ⟩ : PrimitiveIndex) = σ then phaseSum N 1 f S.r S.ξ else 0) := by
    have hn := S.above hN
    by_cases hr : r = 1
    · subst r
      have hχ := level_one' χ rfl
      have hd : ι ≠ σ := fun hh => hn.ne (congrArg Sigma.fst hh)
      subst χ
      rw [mainTerm,ite_eq_left (show selected S 1 1 from Or.inl rfl), ite_eq_left (show (⟨1,1⟩ : PrimitiveIndex) = ι from rfl),ite_eq_right (show (⟨1,1⟩ : PrimitiveIndex) ≠ σ from hd), add_zero]
    have h₁ : (⟨r,χ⟩ : PrimitiveIndex) ≠ ι := fun hh => hr (congrArg Sigma.fst hh)
    rw [ite_eq_right h₁,zero_add,mainTerm]
    by_cases hh : (⟨r,χ⟩ : PrimitiveIndex) = σ
    · rw [ite_eq_left (show selected S r χ from Or.inr hh),ite_eq_left hh]
      have hz := phase_eq N f hh
      change phaseSum N 1 f r χ = phaseSum N 1 f S.r S.ξ at hz
      exact hz
    · rw [ite_eq_right (fun h => hh (h.resolve_left hr)),ite_eq_right hh]
  unfold primitiveTotal
  simp_rw [he,sum_add_distrib]
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive := conductor_one
  have ha := primitive_total_point q 1 1 (phaseSum N 1 f 1 1)
  have hb := primitive_total_point q S.r S.ξ (phaseSum N 1 f S.r S.ξ)
  unfold primitiveTotal at ha hb
  unfold ι σ
  rw [ha,hb,ite_eq_left (And.intro (Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩) hp),
    principal_value hN]
  by_cases hd : S.r ∣ q
  · rw [ite_eq_left hd,ite_eq_left (And.intro (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩)
      (S.active hq hq' hd).2.2)]
  · rw [ite_eq_right hd,ite_eq_right (fun h => hd (Nat.dvd_of_mem_divisors h.1))]

theorem whole_orthogonal [NeZero q] (hN : 0 < N) (hq : q.Coprime N) (f : ℕ → ℝ) :
    (((∑ i ∈ center N, if q ∣ N-i then f i else 0):ℝ):ℂ) * q.totient =
    primitiveTotal q (fun r χ => phaseSum N (q/r) f r χ) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hq.symm
  have he (i : ℕ) (hi : i ∈ center N) : (N:ZMod q) = (i:ZMod q) ↔ q ∣ N-i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (mem_center.mp hi).1.le,sub_eq_zero]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, conj (χ N) *
          ∑ i ∈ center N, (f i:ℂ) * χ i := by
      simp only [mul_sum]
      rw [sum_comm,Complex.ofReal_sum,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have h (χ : DirichletCharacter ℂ q) :
          conj (χ N) * ((f i:ℂ) * χ i) = f i * (conj (χ N) * χ i) := mul_left_comm _ _ _
      simp_rw [h]
      rw [← mul_sum,char_delta hu]
      by_cases hv : q ∣ N-i
      · rw [ite_eq_left hv,ite_eq_left ((he i hi).mpr hv)]
      · rw [ite_eq_right hv,ite_eq_right (mt (he i hi).mp hv)]; simp
    _ = _ := by
      rw [conductor_sum,primitiveTotal]
      refine sum_congr rfl fun r _ => sum_congr rfl fun χ _ => ?_
      have hd := Nat.dvd_of_mem_divisors r.property
      have ht : q = r.val*(q/r.val) := (Nat.mul_div_cancel' hd).symm
      have hc := hq.symm.of_dvd_right (Nat.div_dvd_of_dvd hd)
      rw [phaseSum,sample_eq hN,induced_nat χ ht,ite_eq_left hc,sum_filter]
      apply congrArg (fun z : ℂ => conj (χ N) * z)
      refine sum_congr rfl fun i _ => ?_
      rw [induced_nat χ ht,mul_ite,mul_zero]

def defect (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) : Spectrum :=
  fun r χ => phaseSum N (q/r) f r χ - mainTerm S f r χ

theorem residual_bound (hN : 1 < N) (hq : q ∈ moduli N) (S : Star N Q) (f : ℕ → ℝ) :
    |residual S f q| ≤ ‖primitiveTotal q (defect S f q)‖ / q.totient := by
  obtain ⟨⟨hp,ht⟩,hc,_⟩ := (show (1 ≤ q ∧ q ≤ N) ∧ q.Coprime N ∧ _ from
    ⟨mem_Icc.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩)
  have hn : 0 < N := by omega
  let _ : NeZero q := ⟨(show 0 < q from hp).ne'⟩
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume; positivity
  have hq' : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have he : primitiveTotal q (defect S f q) =
      primitiveTotal q (fun r χ => phaseSum N (q/r) f r χ) - primitiveTotal q (mainTerm S f) := by
    simp only [primitiveTotal,defect,sum_sub_distrib]
  rw [le_div_iff₀ hq', ← abs_of_pos hq', ← abs_mul]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [he,← whole_orthogonal hn hc,main_total hn hp ht,residual,
    sub_mul, div_mul_cancel₀ _ hq'.ne', Complex.sub_re,Complex.add_re,Complex.mul_re]
  by_cases hd : S.r ∣ q <;>
    simp [hd,phaseSum,sample_eq hn,amplitude,mul_div_cancel₀ _ hv.ne']

end SpectralChen.Boxes