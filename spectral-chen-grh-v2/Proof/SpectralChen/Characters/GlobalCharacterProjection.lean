import SpectralChen.Characters.GlobalCharacterBound

/-!
# The hit polynomial and its conductor bound

This identifies the exact product on the head and the alternating
binomial polynomial on the tail with the signed divisor expansion.
The equality is valid on the full rectangle, including products
larger than the target.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier.Signed
open Finset
open scoped Classical

variable {Q d N D m : ℕ}

def hit (N m p : ℕ) : Prop := (N : ZMod p) = m

def sign (N m p : ℕ) : ℂ := if hit N m p then -1 else 0

def hits (R : Finset ℕ) (N m : ℕ) : ℕ := (R.filter (hit N m)).card

def projection (Q : ℕ) (T : Finset ℕ) (k N m : ℕ) : ℂ :=
  (if hits (Q.primeFactors \ T) N m = 0 then 1 else 0) *
    ∑ j ∈ range (k+1), (-1 : ℂ)^j * ((hits (Q.primeFactors ∩ T) N m).choose j : ℂ)

private theorem modEq_factors (hd : Squarefree d) (h : N ≤ m) :
    N ≡ m [MOD d] ↔ ∀ p ∈ d.primeFactors, N ≡ m [MOD p] := by
  rcases h.eq_or_lt with e|e
  · subst m
    simp [Nat.ModEq]
  simp_rw [Nat.modEq_iff_dvd' e.le]
  constructor
  · exact fun he _ hp => (Nat.dvd_of_mem_primeFactors hp).trans he
  · intro hf
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff
      (Nat.sub_pos_of_lt e).ne']
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hf p hp,
      (Nat.sub_pos_of_lt e).ne'⟩

theorem hit_iff (hd : Squarefree d) (N m : ℕ) :
    hit N m d ↔ ∀ p ∈ d.primeFactors, hit N m p := by
  simp only [hit,ZMod.natCast_eq_natCast_iff]
  rcases le_total N m with h|h
  · exact modEq_factors hd h
  · exact ⟨fun he p hp => ((modEq_factors hd h).mp he.symm p hp).symm,
      fun he => ((modEq_factors hd h).mpr (fun p hp => (he p hp).symm)).symm⟩

theorem sign_product (hd : Squarefree d) (N m : ℕ) :
    (∏ p ∈ d.primeFactors, sign N m p) =
      if hit N m d then (-1:ℂ)^d.primeFactors.card else 0 := by
  split
  · next h =>
      rw [← prod_const]
      exact prod_congr rfl fun p hp => ite_eq_left ((hit_iff hd N m).mp h p hp)
  · next h =>
      rw [hit_iff hd] at h
      push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact prod_eq_zero hp (ite_eq_right hn)

private theorem signed_sum (R : Finset ℕ) (N m k : ℕ) :
    (∑ S ∈ R.powersetCard k, ∏ p ∈ S, sign N m p) =
      (-1:ℂ)^k * ((hits R N m).choose k : ℂ) := by
  rw [hits,← card_powersetCard, mul_comm,← nsmul_eq_mul,← sum_const]
  have hsub : (R.filter (hit N m)).powersetCard k ⊆ R.powersetCard k := by
    intro S hS
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨h.trans (filter_subset _ _),hc⟩
  rw [← sum_subset hsub (by
    intro S hS hn
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hS
    have hh : ¬ ∀ p ∈ S, hit N m p := fun ht => hn (mem_powersetCard.mpr
      ⟨fun p hp => mem_filter.mpr ⟨h hp,ht p hp⟩,hc⟩)
    push Not at hh
    obtain ⟨p,hp,hh⟩ := hh
    exact prod_eq_zero hp (ite_eq_right hh))]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨h,hc⟩ := mem_powersetCard.mp hS
  rw [← hc,← prod_const]
  exact prod_congr rfl fun p hp => ite_eq_left (mem_filter.mp (h hp)).2

theorem truncated_hits (R : Finset ℕ) (N m k : ℕ) :
    truncated (sign N m) R k = ∑ j ∈ range (k+1),
      (-1 : ℂ)^j * ((hits R N m).choose j : ℂ) := by
  induction k with
  | zero => simp [truncated_zero]
  | succ k ih => rw [truncated_succ,ih,signed_sum,sum_range_succ _ (k+1)]

theorem no_hits (R : Finset ℕ) (N m : ℕ) :
    (∏ p ∈ R, (1 + sign N m p)) = if hits R N m = 0 then 1 else 0 := by
  split
  · next h =>
      apply prod_eq_one
      intro p hp
      have h' : ¬hit N m p := fun he => (card_pos.mpr
        (show (R.filter (hit N m)).Nonempty from ⟨p,mem_filter.mpr ⟨hp,he⟩⟩)).ne' h
      simp [sign,h']
  · next h =>
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact prod_eq_zero (mem_filter.mp hp).1 (by simp [sign,(mem_filter.mp hp).2])

theorem projection_eq (h : Squarefree Q) (T : Finset ℕ) (k N m : ℕ) :
    projection Q T k N m =
      ∑ d ∈ Q.divisors, if hit N m d then monomial T k d else 0 := by
  rw [projection,← no_hits,← truncated_hits,← Signed.split,constrained,sum_filter]
  have hs (s : Finset ℕ) (hs : s ∈ Q.primeFactors.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ hs ?_ ?_
  · intro s ht
    have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)
    exact Nat.mem_divisors.mpr ⟨hd.trans Q.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree
      (h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro S hS
    have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp hS)).trans
      Q.prod_primeFactors_dvd
    have ht := sign_product (h.squarefree_of_dvd hd) N m
    rw [hs S hS] at ht
    simp only [monomial,hs S hS,ht]
    split_ifs <;> rfl


def projected (X : Rectangle) (Q : ℕ) (T : Finset ℕ) (k N : ℕ) : ℂ :=
  ∑ q ∈ X.short, ∑ r ∈ X.long, ∑ s ∈ X.long,
    projection Q T k N (q*r*s) * (X.u q * X.v r * X.v s)

theorem expanded (X : Rectangle) (h : Squarefree Q) (T : Finset ℕ) (k N : ℕ) :
    projected X Q T k N = ∑ d ∈ Q.divisors, monomial T k d * X.original N d := by
  unfold projected Rectangle.original
  simp_rw [projection_eq h,sum_mul,mul_sum]
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun s _ => ?_
  exact sum_congr rfl fun d _ => by simp [hit,ite_mul,mul_ite]

theorem projected_bound (X : Rectangle) (hQ : Squarefree Q) (ho : Odd Q)
    (hN : N.Coprime Q) (hu : X.UnitsAt Q) (T : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (τ : ℝ) (hw : ∀ p ∈ X.short, X.u p = mellin τ p)
    (V : ℕ → ℝ) (hV : ∀ f ∈ Q.divisors.erase 1, ∀ χ ∈ primitives f,
        ‖twist X.long X.v χ‖ ≤ V f) :
    ‖projected X Q T k N -
      ((∏ p ∈ Q.primeFactors \ T, (1 + localWeight p)) *
        truncated localWeight (Q.primeFactors ∩ T) k) * X.original N 1‖ ≤
      ∑ f ∈ Q.divisors.erase 1, weight Q T k f * Real.sqrt (survival f) *
        Real.sqrt (mass X.short + spacing X.short D / f) * V f ^ 2 := by
  rw [expanded X hQ]
  have h := bound X hQ ho hN hu T k hs hd τ hw V hV
  rw [evaluation hQ (one_dvd Q)] at h
  simpa using h

theorem quadratic (Q : ℕ) (T : Finset ℕ) (N m : ℕ) :
    projection Q T 2 N m =
      (if hits (Q.primeFactors \ T) N m = 0 then 1 else 0) *
      (1 - (hits (Q.primeFactors ∩ T) N m : ℂ) +
       ((hits (Q.primeFactors ∩ T) N m).choose 2 : ℂ)) := by
  simp [projection,sum_range_succ,sub_eq_add_neg]

end SpectralChen.Intervals.Fourier.Signed

#print axioms SpectralChen.Intervals.Fourier.Signed.projected_bound
#print axioms SpectralChen.Intervals.Fourier.Rectangle.actual_sum_bound
#print axioms SpectralChen.Intervals.Fourier.mellin_second_moment
