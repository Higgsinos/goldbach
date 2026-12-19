import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One signed observation and the two-sided capacity update

The functional can be the actual prime or triple measurement minus its
reference mean. The local spectral bounds enter only as initial bounds.
The update is independent of how these bounds were obtained.
-/
noncomputable section
namespace SpectralChen.SignedStep

section Measurement
variable {Ω : Type*} (hit : ℕ → Ω → ℝ) (g lam : ℕ → ℝ)

/-- The coordinate at position n has readings 1 and -g p * lam n. -/
def reading (n p : ℕ) (u : Ω) : ℝ :=
  (1 + g p * lam n) * hit p u - g p * lam n

theorem on_hit {n p : ℕ} {u : Ω} (h : hit p u = 1) :
    reading hit g lam n p u = 1 := by simp [reading, h]

theorem on_miss {n p : ℕ} {u : Ω} (h : hit p u = 0) :
    reading hit g lam n p u = -(g p * lam n) := by simp [reading, h]

/-- The selected primes are listed from largest to smallest.
The first position is 1 when forming a measurement. -/
def packet (n : ℕ) (A : List ℕ) (u : Ω) : ℝ :=
  match A with
  | [] => 1
  | p :: tail => reading hit g lam n p u * packet (n+1) tail u

/-- Appending a smaller prime leaves every previous position unchanged. -/
theorem packet_append (n : ℕ) (A : List ℕ) (p : ℕ) (u : Ω) :
    packet hit g lam n (A ++ [p]) u =
      packet hit g lam n A u * reading hit g lam (n + A.length) p u := by
  induction A generalizing n with
  | nil => simp [packet]
  | cons q A ih =>
    simp only [List.cons_append, packet, List.length_cons, ih]
    rw [show n + 1 + A.length = n + (A.length + 1) by omega, mul_assoc]

/-- s is the outer normalization, for example phi(QA) / C.
B is the indicator of no hits in the old prefix. -/
def measure (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (B : Ω → ℝ) (A : List ℕ) : ℝ :=
  s * Δ (fun u => B u * packet hit g lam 1 A u)

def extend (B : Ω → ℝ) (p : ℕ) (u : Ω) : ℝ := B u * (1 - hit p u)

variable (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (B : Ω → ℝ) (A : List ℕ) (p : ℕ)

/-- The factor 1 / g p in the shifted normalization is p-1 at a prime p. -/
theorem recurrence (hg : g p ≠ 0) :
    (1 + g p * lam (1 + A.length)) * measure hit g lam Δ s (extend hit B p) A =
      measure hit g lam Δ s B A -
        g p * measure hit g lam Δ (s / g p) B (A ++ [p]) := by
  have hfun :
      (1 + g p * lam (1 + A.length)) •
        (fun u => extend hit B p u * packet hit g lam 1 A u) =
      (fun u => B u * packet hit g lam 1 A u) -
        (fun u => B u * packet hit g lam 1 (A ++ [p]) u) := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, packet_append, extend, reading]
    ring
  have h := congrArg Δ hfun
  rw [map_smul, smul_eq_mul, map_sub] at h
  unfold measure
  rw [mul_left_comm, h, mul_sub, ← mul_assoc (g p), mul_div_cancel₀ _ hg]

theorem inactive (hp : ∀ u, hit p u = 0) :
    measure hit g lam Δ s (extend hit B p) A = measure hit g lam Δ s B A := by
  have h : extend hit B p = B := by funext u; simp [extend, hp]
  rw [h]

end Measurement

/-- Normalize the old and shifted measurements by v, and the extended
measurement by (1-g)v. The mass x is the ratio g/(1-g). -/
theorem normalize {old child next g v ρ : ℝ} (hg : g < 1) (hv : 0 < v)
    (h : (1+ρ)*next = old - g*child) :
    (1+ρ)*(next / ((1-g)*v)) =
      old/v + g/(1-g)*(old/v - child/v) := by
  have h₁ := (sub_pos.mpr hg).ne'
  rw [← mul_div_assoc, h]
  field_simp
  ring

theorem prime_mass (p : ℝ) (hp : 2 < p) :
    (1/(p-1)) / (1 - 1/(p-1)) = 1/(p-2) := by
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  have h₃ : 1 - 1/(p-1) ≠ 0 := (sub_pos.mpr
    ((div_lt_one (by linarith : 0 < p-1)).mpr (by linarith))).ne'
  apply (div_eq_div_iff h₃ h₂).mpr
  field_simp
  ring

/-- Values are pairs of upper bounds on the discrepancy and its negative.
Indices label the available logarithmic modulus budgets. -/
abbrev Bounds := ℕ → ℝ × ℝ

def Valid (cap : ℝ) (P : Bounds) : Prop :=
  ∀ k, 0 ≤ (P k).1 ∧ 0 ≤ (P k).2 ∧ (P k).2 ≤ cap

def Encloses (P : ℝ × ℝ) (a : ℝ) : Prop := a ≤ P.1 ∧ -a ≤ P.2

def bump (x a b : ℝ) := a + x * (a + b)

/-- Below the shift j only the independent negative-side cap is needed. -/
def step (cap x : ℝ) (j : ℕ) (P : Bounds) : Bounds := fun k =>
  if j ≤ k then
    (bump x (P k).1 (P (k-j)).2, min cap (bump x (P k).2 (P (k-j)).1))
  else (bump x (P k).1 cap, cap)

variable {cap x y a b c d ρ old child next : ℝ} {j k : ℕ} {P Q : Bounds}

private theorem bump_inc (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ bump x a b := le_add_of_nonneg_right (mul_nonneg hx (add_nonneg ha hb))

private theorem bump_order (hx : 0 ≤ x) (hac : a ≤ c) (hbd : b ≤ d) :
    bump x a b ≤ bump x c d :=
  add_le_add hac (mul_le_mul_of_nonneg_left (add_le_add hac hbd) hx)

private theorem upper (hx : 0 ≤ x) (hr : 0 ≤ ρ)
    (heq : (1+ρ)*next = old + x*(old-child))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : old ≤ a) (hc : -child ≤ b) :
    next ≤ bump x a b := by
  have h := bump_order hx ho hc
  by_contra! hlt
  have hn := ha.trans ((bump_inc hx ha hb).trans hlt.le)
  unfold bump at *
  linarith only [h, heq, hlt, mul_nonneg hr hn]

/-- Both signs of the normalized recurrence, including the first failed
capacity test. The cap comes from a separate lattice estimate. -/
theorem propagate (hp : Valid cap P) (hx : 0 ≤ x) (hr : 0 ≤ ρ)
    (heq : (1+ρ)*next = old + x*(old-child))
    (ho : Encloses (P k) old)
    (hc : if j ≤ k then Encloses (P (k-j)) child else -child ≤ cap)
    (hcap : -next ≤ cap) : Encloses (step cap x j P k) next := by
  unfold step
  split
  · rename_i h
    rw [ite_eq_left h] at hc
    refine ⟨upper hx hr heq (hp k).1 (hp (k-j)).2.1 ho.1 hc.2, le_min hcap ?_⟩
    exact upper (old := -old) (child := -child) hx hr (by linarith only [heq])
      (hp k).2.1 (hp (k-j)).1 ho.2 (by simpa using hc.1)
  · rename_i h
    rw [ite_eq_right h] at hc
    exact ⟨upper hx hr heq (hp k).1 ((hp k).2.1.trans (hp k).2.2) ho.1 hc, hcap⟩

/-- If the coordinate is inactive the discrepancy before normalization
is unchanged. The same array update is still an upper bound. -/
theorem propagate_inactive (hp : Valid cap P) (hx : 0 ≤ x)
    (ho : Encloses (P k) old) (heq : next = (1+x)*old) (hcap : -next ≤ cap) :
    Encloses (step cap x j P k) next := by
  refine propagate (child := 0) (ρ := 0) hp hx le_rfl (by rw [heq]; ring) ho ?_ hcap
  split
  · exact ⟨(hp _).1, by rw [neg_zero]; exact (hp _).2.1⟩
  · rw [neg_zero]
    exact (hp k).2.1.trans (hp k).2.2

theorem inflation (hp : Valid cap P) (hx : 0 ≤ x) : P ≤ step cap x j P := by
  intro k
  unfold step
  split
  · exact ⟨bump_inc hx (hp k).1 (hp (k-j)).2.1,
      le_min (hp k).2.2 (bump_inc hx (hp k).2.1 (hp (k-j)).1)⟩
  · exact ⟨bump_inc hx (hp k).1 ((hp k).2.1.trans (hp k).2.2), (hp k).2.2⟩

theorem valid_step (hp : Valid cap P) (hx : 0 ≤ x) : Valid cap (step cap x j P) := by
  intro k
  have h := inflation (j := j) hp hx k
  refine ⟨(hp k).1.trans h.1, (hp k).2.1.trans h.2, ?_⟩
  unfold step
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem step_mono (hx : 0 ≤ x) (h : P ≤ Q) : step cap x j P ≤ step cap x j Q := by
  intro k
  unfold step
  split
  · exact ⟨bump_order hx (h k).1 (h (k-j)).2,
      min_le_min le_rfl (bump_order hx (h k).2 (h (k-j)).1)⟩
  · exact ⟨bump_order hx (h k).1 le_rfl, le_rfl⟩

private theorem bump_mass (h : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bump x a b ≤ bump y a b :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h (add_nonneg ha hb))

theorem mass_mono (hp : Valid cap P) (h : x ≤ y) : step cap x j P ≤ step cap y j P := by
  intro k
  unfold step
  split
  · exact ⟨bump_mass h (hp k).1 (hp (k-j)).2.1,
      min_le_min le_rfl (bump_mass h (hp k).2.1 (hp (k-j)).1)⟩
  · exact ⟨bump_mass h (hp k).1 ((hp k).2.1.trans (hp k).2.2), le_rfl⟩

private theorem indices (hp : Valid cap P) (ha : Antitone P) (hx : 0 ≤ x)
    {i l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) :
    step cap x i P l ≤ step cap x j P k := by
  have h := ha hkl
  unfold step
  by_cases hj : j ≤ k
  · rw [ite_eq_left (hij.trans (hj.trans hkl)), ite_eq_left hj]
    have hd := ha (show k-j ≤ l-i by omega)
    exact ⟨bump_order hx h.1 hd.2, min_le_min le_rfl (bump_order hx h.2 hd.1)⟩
  rw [ite_eq_right hj]
  split
  · exact ⟨bump_order hx h.1 (hp _).2.2, min_le_left _ _⟩
  · exact ⟨bump_order hx h.1 le_rfl, le_rfl⟩

theorem capacity_antitone (hp : Valid cap P) (ha : Antitone P) (hx : 0 ≤ x) :
    Antitone (step cap x j P) :=
  fun _ _ h => indices hp ha hx le_rfl h

theorem shift_mono (hp : Valid cap P) (ha : Antitone P) (hx : 0 ≤ x)
    {i : ℕ} (hij : i ≤ j) : step cap x i P ≤ step cap x j P :=
  fun _ => indices hp ha hx hij le_rfl

private theorem split_upper (hy : 0 ≤ y) (h : bump x a b ≤ c)
    (hac : a ≤ c) (hbd : b ≤ d) : bump (x+y) a b ≤ bump y c d := by
  have hz := mul_le_mul_of_nonneg_left (add_le_add hac hbd) hy
  unfold bump at *
  linarith only [h, hz]

private theorem split_lower (hy : 0 ≤ y) (h : min cap (bump x a b) ≤ c)
    (hac : a ≤ c) (hbd : b ≤ d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min cap (bump (x+y) a b) ≤ min cap (bump y c d) := by
  refine le_min (min_le_left _ _) ?_
  rcases le_total cap (bump x a b) with h₁ | h₁
  · rw [min_eq_left h₁] at h
    exact (min_le_left _ _).trans (h.trans (bump_inc hy hc hd))
  · rw [min_eq_right h₁] at h
    exact (min_le_right _ _).trans (split_upper hy h hac hbd)

/-- A mass split into successive pieces of the same shift gives a
componentwise larger bound, including at entries already at the cap. -/
theorem split_step (hp : Valid cap P) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step cap (x+y) j P ≤ step cap y j (step cap x j P) := by
  intro k
  let R := step cap x j P
  have hi : P ≤ R := inflation hp hx
  have hv : Valid cap R := valid_step hp hx
  change step cap (x+y) j P k ≤ step cap y j R k
  unfold step
  split
  · rename_i h
    have hr : R k = (bump x (P k).1 (P (k-j)).2, min cap (bump x (P k).2 (P (k-j)).1)) :=
      ite_eq_left h
    refine ⟨split_upper hy ?_ (hi k).1 (hi (k-j)).2,
      split_lower hy ?_ (hi k).2 (hi (k-j)).1 (hv k).2.1 (hv (k-j)).1⟩
    · rw [hr]
    · rw [hr]
  · rename_i h
    have hr : R k = (bump x (P k).1 cap, cap) := ite_eq_right h
    exact ⟨split_upper hy (by rw [hr]) (hi k).1 le_rfl, le_rfl⟩


/-- One update applied directly to the normalized linear measurements.
The shifted measurement is needed on both sides only when the shift fits. -/
theorem measured_step {Ω : Type*} (hit : ℕ → Ω → ℝ) (g lam : ℕ → ℝ)
    (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (B : Ω → ℝ) (A : List ℕ) (p : ℕ)
    {v : ℝ} (hv : 0 < v) (hg : 0 < g p) (hg' : g p < 1) (hl : 0 ≤ lam (1 + A.length))
    (hp : Valid cap P) (ho : Encloses (P k) (measure hit g lam Δ s B A / v))
    (hc : if j ≤ k then Encloses (P (k-j))
            (measure hit g lam Δ (s / g p) B (A ++ [p]) / v)
          else -(measure hit g lam Δ (s / g p) B (A ++ [p]) / v) ≤ cap)
    (hcap : -(measure hit g lam Δ s (extend hit B p) A / ((1-g p)*v)) ≤ cap) :
    Encloses (step cap (g p/(1-g p)) j P k)
      (measure hit g lam Δ s (extend hit B p) A / ((1-g p)*v)) :=
  propagate hp (div_nonneg hg.le (sub_nonneg.mpr hg'.le)) (mul_nonneg hg.le hl)
    (normalize hg' hv (recurrence hit g lam Δ s B A p hg.ne')) ho hc hcap

/-- Rounding the coordinate logarithm upwards keeps the displaced
capacity valid for the product modulus. -/
theorem capacity_shift {m p h t : ℝ} (hm : 0 < m) (hp : 0 < p)
    (hj : Real.log p ≤ j*h) (hk : k*h ≤ t - Real.log m) (hjk : j ≤ k) :
    ((k-j : ℕ) : ℝ)*h ≤ t - Real.log (m*p) := by
  rw [Nat.cast_sub hjk, Real.log_mul hm.ne' hp.ne']
  linarith only [hj, hk]

end SpectralChen.SignedStep
