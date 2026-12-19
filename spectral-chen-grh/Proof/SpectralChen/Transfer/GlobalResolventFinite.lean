import SpectralChen.Transfer.GlobalResolventPrimeCap
import SpectralChen.Samples.GlobalProductAmplitude
import SpectralChen.Samples.GlobalSevenScale

/-! E14 for a finite signed sample. All list indices descend. I denotes
the current prefix, including any of the first seven primes. J is the
list of available outer coordinates. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep Real

def E (D : Sample) (I A : List ℕ) :=
  SignedStep.measure (hit D.N) g D.lam (D.μ - D.μ₀) (D.factor A)
    (prefixMask D.N I) A

/-- An extra normalization s allows the cell's own bound for the
reflected mass. The prime samples have s = 1. -/
def value (D : Sample) (s : ℝ) (I A : List ℕ) := E D I A / (v I * s)

def Fits (D : Sample) (t h : ℝ) (A : List ℕ) (k : ℕ) :=
  (k:ℝ)*h ≤ t - D.logProduct A

def Covers (D : Sample) (s t h : ℝ) (J I : List ℕ) (P : Bounds) :=
  ∀ (A : List ℕ), A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) → ∀ k, Fits D t h A k →
    Encloses (P k) (value D s I A)

/-- The cap may also be used after the last permitted spectral shift. -/
def Cap (D : Sample) (s cap : ℝ) (R : List ℕ) :=
  ∀ (J I A : List ℕ), R = J ++ I → A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) →
    -value D s I A ≤ cap

def mass (p : ℕ) := 1 / ((p:ℝ)-2)

variable {D : Sample} {s t h cap : ℝ} {J I A R : List ℕ}
    {P Q : Bounds} {p j k : ℕ}

theorem Fits.shift (hfit : Fits D t h A k) (hj : log p ≤ j*h) (hjk : j ≤ k) :
    Fits D t h (A ++ [p]) (k-j) := by
  have htime := D.time_append A p
  unfold Sample.time at htime
  unfold Fits at *
  rw [Nat.cast_sub hjk]
  linarith only [hfit,htime,hj]

theorem Covers.mono (hc : Covers D s t h J I P) (hle : P ≤ Q) :
    Covers D s t h J I Q := by
  intro A hA ha k hk
  obtain ⟨u,d⟩ := hc A hA ha k hk
  exact ⟨u.trans (hle k).1,d.trans (hle k).2⟩

theorem Covers.inf (hc : Covers D s t h J I P) (hc' : Covers D s t h J I Q) :
    Covers D s t h J I (P ⊓ Q) := by
  intro A hA ha k hk
  obtain ⟨u,d⟩ := hc A hA ha k hk
  obtain ⟨u',d'⟩ := hc' A hA ha k hk
  exact ⟨le_min u u', le_min d d'⟩

theorem normalized (D : Sample) (hs : 0 < s) (hp : 3 ≤ p) (hI : ∀ a ∈ I, 3 ≤ a)
    (A : List ℕ) :
    (1+g p * D.lam (1+A.length)) * value D s (p::I) A =
      value D s I A + mass p * (value D s I A - value D s I (A ++ [p])) := by
  have hv : 0 < v I := by
    induction I with
    | nil => simp [v]
    | cons a I ih =>
      rw [v]
      exact mul_pos (sub_pos.mpr (g_pos (hI a List.mem_cons_self)).2)
        (ih fun q hq => hI q (List.mem_cons_of_mem _ hq))
  have hg := g_pos hp
  have ht : (1+g p*D.lam (1+A.length))*E D (p::I) A =
      E D I A - g p * E D I (A++[p]) := by
    simp only [E,prefixMask,D.factor_append]
    exact recurrence _ _ _ _ _ _ _ _ hg.1.ne'
  have hmass : g p / (1-g p) = mass p :=
    prime_mass _ (by exact_mod_cast (show 2 < p by omega))
  unfold value
  rw [v,mul_assoc,←hmass]
  exact normalize hg.2 (mul_pos hv hs) ht

/-- One coordinate, with three separate cases for a forced miss,
a valid child index, and a last step past the grid boundary. -/
theorem Covers.advance (hc : Covers D s t h (J ++ [p]) I P)
    (hs : 0 < s) (hr : R = J ++ p::I) (ho : ∀ a ∈ R, 3 ≤ a)
    (hc₀ : Cap D s cap R) (hp : Valid cap P) (hj : log p ≤ j*h) :
    Covers D s t h J (p::I) (step cap (mass p) j P) := by
  have h3 := ho p (by simp [hr])
  have hI : ∀ a ∈ I, 3 ≤ a := fun a h => ho a (by simp [hr,h])
  have h3' : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hx : 0 ≤ mass p := div_nonneg (by norm_num) (by linarith)
  intro A hA ha k hk
  have hold := hc A (hA.trans (List.sublist_append_left _ _)) ha k hk
  have hcap := hc₀ _ _ A hr hA ha
  have hrec := normalized D hs h3 hI A
  by_cases hd : p ∣ D.N
  · have hin : E D (p::I) A = E D I A := by
      simp only [E,prefixMask]
      exact inactive _ _ _ _ _ _ _ _ (fun _ => ite_eq_left hd)
    apply propagate_inactive hp hx hold _ hcap
    have hg := g_pos h3
    have hmass : g p/(1-g p) = mass p := prime_mass _ (by linarith)
    have hne := (sub_pos.mpr hg.2).ne'
    unfold value
    rw [hin,v,mul_assoc,←hmass,←div_div]
    have he : 1 + g p/(1-g p) = 1/(1-g p) := by field_simp; ring
    rw [he]
    ring
  · have hρ : 0 ≤ g p * D.lam (1+A.length) := by
      have := (g_pos h3).1
      unfold Sample.lam
      positivity
    have hnew : ∀ a ∈ A ++ [p], ¬a ∣ D.N := by
      intro a hm
      rcases List.mem_append.mp hm with h | h
      · exact ha a h
      · simpa only [List.mem_singleton.mp h] using hd
    apply propagate hp hx hρ hrec hold _ hcap
    split
    · rename_i hle
      exact hc _ (hA.append_right [p]) hnew _ (hk.shift hj hle)
    · exact hc₀ _ _ _ (by simpa [List.append_assoc] using hr) (hA.append_right [p]) hnew


/-- A descending list is folded from its smallest coordinate upward. -/
def advanceAll (cap : ℝ) (j : ℕ) (L : List ℝ) (P : Bounds) :=
  L.foldr (fun x Q => step cap x j Q) P

theorem mass_nonneg (hp : 3 ≤ p) : 0 ≤ mass p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (by linarith)

theorem valid_all {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) (hp : Valid cap P) :
    Valid cap (advanceAll cap j L P) := by
  induction L with
  | nil => exact hp
  | cons x L ih =>
    exact valid_step (ih (fun _ h => hL _ (List.mem_cons_of_mem _ h)))
      (hL x List.mem_cons_self)

theorem Covers.many {B : List ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : R = J ++ (B ++ I)) (ho : ∀ a ∈ R, 3 ≤ a)
    (hc₀ : Cap D s cap R) (hp : Valid cap P) (hj : ∀ p ∈ B, log p ≤ j*h) :
    Covers D s t h J (B ++ I) (advanceAll cap j (B.map mass) P) := by
  induction B generalizing J with
  | nil => simpa [advanceAll] using hc
  | cons p B ih =>
    have he : R = J ++ p :: (B ++ I) := hr
    have hsub : (J ++ [p]) ++ B = J ++ (p::B) := by simp
    have hprev := ih (J:=J++[p]) (by rw [hsub]; exact hc) (by simp [he])
      (fun q h => hj q (List.mem_cons_of_mem _ h))
    have hvalid : Valid cap (advanceAll cap j (B.map mass) P) := by
      apply valid_all _ hp
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact mass_nonneg (ho q (by simp [he,hq]))
    exact hprev.advance hs he ho hc₀ hvalid (hj p List.mem_cons_self)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Covers.many
