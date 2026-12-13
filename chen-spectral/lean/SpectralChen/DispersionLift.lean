import SpectralChen.DispersionHigh

/-!
# From simultaneous divisibility to primitive conductor pairs

Orthogonality is applied to the whole long-divisor sum at one modulus.
Consequently the nonprincipal term retains all long coefficients until
after the sum over those divisors.
-/

noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate

variable {N q d : ℕ} {Z : ℝ} {b : Band}

def qTerm (N d : ℕ) (χ : DirichletCharacter ℂ q) :=
  χ d * ∑ u ∈ quotientInterval N d with u.Coprime N, χ u

def qBand (b : Band) (N : ℕ) (Z : ℝ) (χ : DirichletCharacter ℂ q) :=
  ∑ d ∈ longSet b N Z, (b.cf N d:ℂ) * qTerm N d χ

theorem inter_count (hN : 0 < N) (hd : 0 < d) (hdN : d.Coprime N) (q : ℕ) :
    intersections N d q =
    ((quotientInterval N d).filter (fun u => u.Coprime N ∧ q ∣ N-d*u)).card := by
  unfold intersections
  symm
  refine card_bij (fun u _ => d*u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hw,hc,hq⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := (window_iff hN hd u).mp hw
    exact mem_filter.mpr ⟨mem_center.mpr ⟨by omega,h₁,h₂,hdN.mul_left hc⟩,
      dvd_mul_right _ _,hq⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    obtain ⟨hc,hv,hq⟩ := mem_filter.mp hm
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_center.mp hc
    obtain ⟨u,rfl⟩ := hv
    exact ⟨u,mem_filter.mpr ⟨(window_iff hN hd u).mpr ⟨h₁,h₂⟩,
      (Nat.coprime_mul_iff_left.mp h₃).2,hq⟩,rfl⟩

theorem inter_orthogonal [NeZero q] (hN : 0 < N) (hd : 0 < d)
    (hdN : d.Coprime N) (hqN : q.Coprime N) :
    (intersections N d q:ℂ) * q.totient =
      ∑ χ : DirichletCharacter ℂ q, conj (χ N) * qTerm N d χ := by
  rw [inter_count hN hd hdN q]
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hqN.symm
  simp only [qTerm, mul_sum]
  rw [sum_comm]
  let s := (quotientInterval N d).filter (fun u => u.Coprime N)
  have he : (quotientInterval N d).filter (fun u => u.Coprime N ∧ q ∣ N-d*u) =
    s.filter (fun u => q ∣ N-d*u) := by ext; simp [s,and_assoc]
  rw [he, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hw := (window_iff hN hd i).mp (mem_filter.mp hi).1
  have hle : d*i ≤ N := by have := hw.2; omega
  have hh : (N:ZMod q) = ((d*i:ℕ):ZMod q) ↔ q ∣ N-d*i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero]
  simp_rw [← map_mul, ← Nat.cast_mul]
  rw [char_delta hu]
  simp only [hh]

theorem principal_count [NeZero q] (hdq : d.Coprime q) :
    qTerm N d (1 : DirichletCharacter ℂ q) =
    (((quotientInterval N d).filter (fun u => u.Coprime (N*q))).card : ℂ) := by
  have hv (u : ℕ) : (1 : DirichletCharacter ℂ q) u = if u.Coprime q then 1 else 0 := by
    by_cases h : u.Coprime q
    · rw [ite_eq_left h]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    · rw [ite_eq_right h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  rw [qTerm, hv d, ite_eq_left hdq, one_mul]
  simp_rw [hv]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  simp [Nat.coprime_mul_iff_right]

theorem one_on_unit (hqN : q.Coprime N) :
    (1 : DirichletCharacter ℂ q) N = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hqN.symm)

theorem principal_bound (p : Prepared b N Z) (hd : d ∈ b.mods N)
    (hq : q ∈ moduli N) [NeZero q] :
    ‖qTerm N d (1 : DirichletCharacter ℂ q) / q.totient - expected N d q‖ ≤
      4*Z^2/q.totient := by
  have hz := p.pos
  have hq' := mem_Icc.mp (mem_filter.mp hq).1
  by_cases hv : d.Coprime q
  · rw [principal_count hv, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (principal_error p.npos (Band.mem.mp hd).1.1 hq'.1
      (mem_filter.mp hq).2.1 hv).trans ?_
    have h : tau (N*q) ≤ Z^2 := (tau_mul _ _).trans (by
      rw [sq]; exact mul_le_mul p.tauN (p.ht q hq'.1 hq'.2) (tau_nonneg _) hz.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (by positivity)
  · rw [qTerm, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hv),
      (both_zero hv).2]
    simp
    positivity

theorem qBand_induced {r h : ℕ} (he : q = r*h) (ξ : DirichletCharacter ℂ r) :
    qBand b N Z (changeLevel (show r ∣ q from ⟨h,he⟩) ξ) =
    primitiveBand b N h (longSet b N Z) r ξ := by
  unfold qBand primitiveBand productWindow
  refine sum_congr rfl fun d _ => ?_
  rw [qTerm, induced_nat ξ he]
  have hu : (∑ u ∈ quotientInterval N d with u.Coprime N,
      changeLevel (show r ∣ q from ⟨h,he⟩) ξ u) =
      twisted (Ioc (lo N d) (hi N d)) (cutRight N h) ξ := by
    rw [sum_filter, twisted]
    refine sum_congr rfl fun u _ => ?_
    rw [induced_nat ξ he, cutRight]
    by_cases hu : u.Coprime N <;> by_cases hv : u.Coprime h <;>
      simp [Nat.coprime_mul_iff_right, hu, hv]
    rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left (And.intro hu hv)]
  rw [hu, cutLeft]
  split <;> simp [mul_assoc]

def principalGap (N d q : ℕ) :=
  qTerm N d (1 : DirichletCharacter ℂ q) / q.totient - expected N d q

def remainder (b : Band) (N : ℕ) (Z : ℝ) (q : ℕ) [NeZero q] :=
  (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
    conj (χ N) * qBand b N Z χ) / q.totient

theorem one_split [NeZero q] (hN : 0 < N) (hd : 0 < d)
    (hdN : d.Coprime N) (hqN : q.Coprime N) :
    (intersections N d q : ℂ) - expected N d q =
    principalGap N d q + (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      conj (χ N) * qTerm N d χ)/q.totient := by
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hh := inter_orthogonal hN hd hdN hqN
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    one_on_unit hqN, map_one, one_mul] at hh
  unfold principalGap
  rw [(eq_div_iff ht).mpr hh,add_div]
  ring

def bandPart (b : Band) (N q : ℕ) (s : Finset ℕ) :=
  ∑ d ∈ s, b.cf N d * ((intersections N d q : ℝ)-expected N d q)

theorem band_split [NeZero q] (hN : 0 < N) (hqN : q.Coprime N) :
    (bandPart b N q (longSet b N Z):ℂ) =
      (∑ d ∈ longSet b N Z, (b.cf N d : ℂ) * principalGap N d q) +
        remainder b N Z q := by
  rw [bandPart, Complex.ofReal_sum, remainder]
  simp only [qBand, mul_sum]
  rw [sum_comm (s:=(univ : Finset (DirichletCharacter ℂ q)).erase 1),
    sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hh := Band.mem.mp (long_sub b N Z hd)
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    one_split hN hh.1.1 hh.2.2.1 hqN, mul_add, ← mul_div_assoc, mul_sum]
  congr 2
  exact sum_congr rfl fun χ _ => mul_left_comm _ _ _

end SpectralChen.Mixed