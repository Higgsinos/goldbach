import SpectralChen.Characters.GlobalCharacterConductor

/-!
# Three prime windows on a finite system of congruences

The expansion on one modulus retains the values of induced characters
at nonunits. To regroup at lower conductors the common support must
consist of units at the original level.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

structure Rectangle where
  short : Finset ℕ
  long : Finset ℕ
  u : ℕ → ℂ
  v : ℕ → ℂ

namespace Rectangle

variable (X : Rectangle) {N n d : ℕ}

def UnitsAt (n : ℕ) : Prop :=
  (∀ p ∈ X.short, p.Coprime n) ∧ ∀ p ∈ X.long, p.Coprime n

def original (N n : ℕ) : ℂ :=
  ∑ q ∈ X.short, ∑ r ∈ X.long, ∑ s ∈ X.long,
    if (N : ZMod n) = ((q*r*s : ℕ) : ZMod n) then X.u q * X.v r * X.v s else 0

def wave (N : ℕ) (χ : DirichletCharacter ℂ n) : ℂ :=
  conj (χ N) * twist X.long X.v χ ^ 2 * twist X.short X.u χ

def spectrum (N n : ℕ) : ℂ := ∑ χ ∈ primitives n, X.wave N χ

theorem wave_expand (N : ℕ) (χ : DirichletCharacter ℂ n) :
    X.wave N χ = ∑ q ∈ X.short, ∑ r ∈ X.long, ∑ s ∈ X.long,
      (conj (χ N) * χ ((q*r*s : ℕ) : ZMod n)) * (X.u q * X.v r * X.v s) := by
  rw [wave, sq, twist, twist, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_comm _ (X.u q * χ q), ← mul_assoc, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  simp only [Nat.cast_mul, map_mul]
  ring

theorem orthogonality [NeZero n] (hN : N.Coprime n) :
    (∑ χ : DirichletCharacter ℂ n, X.wave N χ) = (n.totient : ℂ) * X.original N n := by
  have hN' := (ZMod.isUnit_iff_coprime N n).mpr hN
  simp_rw [wave_expand]
  rw [original,sum_comm,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul,delta,matchUnit,and_iff_right hN']
  split <;> simp

theorem changeLevel_unit (h : d ∣ n) (χ : DirichletCharacter ℂ d)
    {m : ℕ} (hm : m.Coprime n) : changeLevel h χ m = χ m := by
  have hu := (ZMod.isUnit_iff_coprime m n).mpr hm
  have he := changeLevel_eq_cast_of_dvd χ h hu.unit
  rw [IsUnit.unit_spec,ZMod.cast_natCast h] at he
  exact he

theorem twist_changeLevel (h : d ∣ n) (χ : DirichletCharacter ℂ d)
    {s : Finset ℕ} (hs : ∀ m ∈ s, m.Coprime n) (w : ℕ → ℂ) :
    twist s w (changeLevel h χ) = twist s w χ := by
  refine sum_congr rfl fun m hm => ?_
  rw [changeLevel_unit h χ (hs m hm)]

theorem wave_changeLevel (h : d ∣ n) (χ : DirichletCharacter ℂ d)
    (hN : N.Coprime n) (hu : X.UnitsAt n) :
    X.wave N (changeLevel h χ) = X.wave N χ := by
  rw [wave,changeLevel_unit h χ hN,twist_changeLevel h χ hu.1,twist_changeLevel h χ hu.2,wave]

theorem level [NeZero n] (hN : N.Coprime n) (hu : X.UnitsAt n) :
    X.original N n = (∑ d ∈ n.divisors, X.spectrum N d) / (n.totient : ℂ) := by
  have ht : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  rw [eq_div_iff ht,mul_comm,← orthogonality X hN,packet_decomposition]
  refine sum_congr rfl fun d hd => ?_
  rw [packet_sum (Nat.dvd_of_mem_divisors hd),spectrum]
  exact sum_congr rfl fun χ _ => X.wave_changeLevel _ χ hN hu

def coefficient (T : Finset ℕ) (a : ℕ → ℂ) (f : ℕ) : ℂ :=
  ∑ n ∈ T with f ∣ n, a n / (n.totient : ℂ)

theorem grouped {Q : ℕ} (hQ : Q ≠ 0) (hN : N.Coprime Q) (hu : X.UnitsAt Q)
    {T : Finset ℕ} (hT : ∀ n ∈ T, n ∣ Q) (a : ℕ → ℂ) :
    (∑ n ∈ T, a n * X.original N n) =
      ∑ f ∈ Q.divisors, coefficient T a f * X.spectrum N f := by
  unfold coefficient
  simp_rw [sum_filter,sum_mul]
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun n hn => ?_
  have h := hT n hn
  have : NeZero n := ⟨ne_zero_of_dvd_ne_zero hQ h⟩
  have hx : X.UnitsAt n := ⟨fun m hm => (hu.1 _ hm).of_dvd_right h,
    fun m hm => (hu.2 _ hm).of_dvd_right h⟩
  rw [level X (hN.of_dvd_right h) hx, sum_div, mul_sum]
  have he : Q.divisors.filter (fun f => f ∣ n) = n.divisors := by
    ext f
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun hf => ⟨hf.2,NeZero.ne _⟩,fun hf => ⟨⟨hf.1.trans h,hQ⟩,hf.1⟩⟩
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,he]
  refine sum_congr rfl fun f _ => ?_
  ring


theorem principal (N : ℕ) : X.spectrum N 1 = X.original N 1 := by
  have h := X.level (Nat.coprime_one_right N) ⟨fun _ _ => Nat.coprime_one_right _,
    fun _ _ => Nat.coprime_one_right _⟩
  simpa using h.symm

theorem grouped_bound {Q D : ℕ} (hQ : Squarefree Q) (ho : Odd Q)
    (hN : N.Coprime Q) (hu : X.UnitsAt Q)
    {T : Finset ℕ} (hT : ∀ n ∈ T, n ∣ Q) (a : ℕ → ℂ)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    (V : ℕ → ℝ) (hV : ∀ f ∈ Q.divisors.erase 1, ∀ χ ∈ primitives f,
        ‖twist X.long X.v χ‖ ≤ V f) :
    ‖(∑ n ∈ T, a n * X.original N n) - coefficient T a 1 * X.original N 1‖ ≤
      ∑ f ∈ Q.divisors.erase 1,
        (f.totient : ℝ) * ‖coefficient T a f‖ * Real.sqrt (survival f) *
          Real.sqrt (mass X.short + spacing X.short D / f) * V f ^ 2 := by
  have h₁ : 1 ∈ Q.divisors := Nat.mem_divisors.mpr ⟨one_dvd Q,hQ.ne_zero⟩
  rw [grouped X hQ.ne_zero hN hu hT, ← add_sum_erase _ _ h₁,principal,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  have h := Nat.dvd_of_mem_divisors (mem_erase.mp hf).2
  have : NeZero f := ⟨ne_zero_of_dvd_ne_zero hQ.ne_zero h⟩
  have oddf : Odd f := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right h)
  exact primitive_bound oddf (hQ.squarefree_of_dvd h) hs hd hw N
    (coefficient T a f) (twist X.long X.v) (hV f hf)

end Rectangle
end SpectralChen.Intervals.Fourier
