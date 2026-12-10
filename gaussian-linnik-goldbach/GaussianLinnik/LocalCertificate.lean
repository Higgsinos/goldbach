import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace GaussianLinnik.LocalCertificate

/-- An odd Gaussian prime factor: either a root of `X² + 1` over `F_p`,
or the inert quadratic residue field over `F_p`. -/
inductive Factor where
  | split (p root : Nat)
  | inert (p : Nat)
  deriving DecidableEq, Repr

def Factor.norm : Factor → Nat
  | .split p _ => p
  | .inert p => p * p

def normLimit : Nat := 150

/-- Trial division over the integers from `2` through `p-1`. -/
def trialPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all fun d => decide (p % d ≠ 0)

theorem trialPrime_iff (p : Nat) : trialPrime p = true ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt']
  simp only [trialPrime, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨hp, fun d hd hdp => hm d ⟨hd, by rwa [Nat.add_sub_of_le hp]⟩⟩
  · rintro ⟨hp, hm⟩
    exact ⟨hp, fun d hd => hm d hd.1 (by simpa [Nat.add_sub_of_le hp] using hd.2)⟩

/-- Each split prime contributes both roots, hence two distinct factors. -/
def smallPrimeFactors : List Factor :=
  (List.range' 3 (normLimit - 2)).flatMap fun p =>
    if trialPrime p then
      if p % 4 == 1 then
        ((List.range p).filter fun r => r * r % p == p - 1).map (Factor.split p)
      else if p * p ≤ normLimit then [.inert p] else []
    else []

/-- Choose squarefree products by retaining or omitting each factor once. The
unit product is included. Dividing the remaining budget enforces the norm cutoff. -/
def productsWithin : List Factor → Nat → List (List Factor)
  | [], budget => if 0 < budget then [[]] else []
  | f :: fs, budget =>
      let without := productsWithin fs budget
      if f.norm ≤ budget then
        without ++ (productsWithin fs (budget / f.norm)).map (f :: ·)
      else without

def smallProducts : List (List Factor) := productsWithin smallPrimeFactors normLimit

def productNorm (fs : List Factor) : Nat := (fs.map Factor.norm).prod

private theorem productNorm_pos (fs : List Factor) (h : ∀ f ∈ fs, 0 < Factor.norm f) :
    0 < productNorm fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    exact Nat.mul_pos (h f (by simp)) (ih fun g hg => h g (by simp [hg]))

/-- The enumeration is exact for every list of positive-norm factors. -/
theorem mem_productsWithin {factors fs : List Factor} {budget : Nat}
    (h : ∀ f ∈ factors, 0 < Factor.norm f) :
    fs ∈ productsWithin factors budget ↔ fs.Sublist factors ∧ productNorm fs ≤ budget := by
  induction factors generalizing fs budget with
  | nil =>
    cases fs <;> cases budget <;> simp [productsWithin, productNorm]
  | cons f factors ih =>
    have hf := h f (by simp)
    have hrest : ∀ g ∈ factors, 0 < Factor.norm g := fun g hg => h g (by simp [hg])
    constructor
    · intro hm
      by_cases hfit : f.norm ≤ budget
      · simp only [productsWithin, ite_eq_left hfit, List.mem_append, List.mem_map] at hm
        rcases hm with hm | ⟨rest, hm, rfl⟩
        · obtain ⟨hs, hn⟩ := (ih hrest).mp hm
          exact ⟨hs.cons _, hn⟩
        · obtain ⟨hs, hn⟩ := (ih hrest).mp hm
          exact ⟨hs.cons_cons _, by
            simpa [productNorm, Nat.mul_comm] using (Nat.le_div_iff_mul_le hf).mp hn⟩
      · obtain ⟨hs, hn⟩ := (ih hrest).mp (by simpa [productsWithin, hfit] using hm)
        exact ⟨hs.cons _, hn⟩
    · rintro ⟨hsub, hn⟩
      rcases List.sublist_cons_iff.mp hsub with hskip | ⟨rest, heq, hkeep⟩
      · have hm := (ih hrest).mpr ⟨hskip, hn⟩
        by_cases hfit : f.norm ≤ budget <;> simp [productsWithin, hfit, hm]
      · subst fs
        have hp := productNorm_pos rest (fun g hg => hrest g (hkeep.subset hg))
        have hm : f.norm * productNorm rest ≤ budget := hn
        have hfit : f.norm ≤ budget :=
          (Nat.le_mul_of_pos_right _ hp).trans hm
        have hr : productNorm rest ≤ budget / f.norm :=
          (Nat.le_div_iff_mul_le hf).mpr (by simpa [Nat.mul_comm] using hm)
        have hmem := (ih hrest).mpr ⟨hkeep, hr⟩
        simp only [productsWithin, ite_eq_left hfit, List.mem_append, List.mem_map]
        exact Or.inr ⟨rest, hmem, rfl⟩

def weightDenominator (fs : List Factor) : Nat := (fs.map fun f => f.norm - 2).prod

/-- Radices for the mixed-radix encoding of the CRT coordinates. Each inert
factor stores the real digit first, followed by the imaginary digit. -/
def radices (fs : List Factor) : List Nat :=
  fs.flatMap fun
    | .split p _ => [p]
    | .inert p => [p, p]

theorem radices_prod (fs : List Factor) : (radices fs).prod = productNorm fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | split p r =>
      change (p :: radices fs).prod = p * productNorm fs
      simp [ih]
    | inert p =>
      change (p :: p :: radices fs).prod = (p * p) * productNorm fs
      simp [ih, Nat.mul_assoc]

/-- Add encoded CRT residues coordinate by coordinate. -/
def addResidues : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | p :: ps, a, b => (a % p + b % p) % p + p * addResidues ps (a / p) (b / p)

theorem addResidues_lt (rs : List Nat) (h : ∀ p ∈ rs, 0 < p) (a b : Nat) :
    addResidues rs a b < rs.prod := by
  induction rs generalizing a b with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (by simp [hq])) (a / p) (b / p)
    let rest := addResidues ps (a / p) (b / p)
    change (a % p + b % p) % p + p * rest < p * ps.prod
    calc
      _ < p + p * rest := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
      _ = p * (rest + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ p * ps.prod := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hr)

/-- The encoded image of `1` (including `0` in the one-element ring). -/
def one : List Factor → Nat
  | [] => 0
  | .split p _ :: fs => 1 + p * one fs
  | .inert p :: fs => 1 + p * p * one fs

/-- Multiply by `1+i`: multiply by `1+r` in split coordinates and send
`(a,b)` to `(a-b,a+b)` in inert coordinates. -/
def mulOnePlusI : List Factor → Nat → Nat
  | [], _ => 0
  | .split p r :: fs, x =>
      x % p * (1 + r) % p + p * mulOnePlusI fs (x / p)
  | .inert p :: fs, x =>
      let a := x % p
      let b := x / p % p
      (a + p - b) % p + p * ((a + b) % p + p * mulOnePlusI fs (x / p / p))

private def orbitAux (fs : List Factor) (first : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, x =>
      let y := mulOnePlusI fs x
      x :: (if y = first then [] else orbitAux fs first fuel y)

private theorem orbitAux_getElem (fs : List Factor) (first fuel x j : Nat)
    (hj : j < (orbitAux fs first fuel x).length) :
    (orbitAux fs first fuel x)[j] = Nat.iterate (mulOnePlusI fs) j x := by
  induction fuel generalizing x j with
  | zero => simp [orbitAux] at hj
  | succ fuel ih =>
    cases j with
    | zero => rfl
    | succ j =>
      by_cases h : mulOnePlusI fs x = first
      · simp [orbitAux, h] at hj
      · simpa [orbitAux, h, Nat.iterate] using
          ih (mulOnePlusI fs x) j (by simpa [orbitAux, h] using hj)

/-- The orbit starts at `1`; by periodicity this is also the set of powers
with positive exponents over one period. -/
def orbit (fs : List Factor) : List Nat :=
  orbitAux fs (one fs) (productNorm fs) (one fs)

theorem orbit_getElem (fs : List Factor) (j : Nat) (hj : j < (orbit fs).length) :
    (orbit fs)[j] = Nat.iterate (mulOnePlusI fs) j (one fs) :=
  orbitAux_getElem fs (one fs) (productNorm fs) (one fs) j hj

def orbitValid (fs : List Factor) : Bool :=
  let os := orbit fs
  !os.isEmpty && os.Nodup &&
    os.all (· < productNorm fs) &&
    mulOnePlusI fs (os.getLastD 0) == one fs

/-- For each orbit point, tabulate translation of all residues by that point. -/
def translations (fs : List Factor) : List (List Nat) :=
  let rs := radices fs
  let residues := List.range (productNorm fs)
  (orbit fs).map fun a => residues.map (addResidues rs a)

/-- Starting with the previous histogram, each translation adds its whole
histogram to the new one. Indices are the encoded target residues. -/
def convolutionStep (n : Nat) (tables : List (List Nat)) (counts : Array Nat) : Array Nat :=
  tables.foldl
    (fun next table =>
      (table.zipIdx).foldl
        (fun next (target, source) => next.set! target (next[target]! + counts[source]!))
        next)
    (Array.replicate n 0)

def initialCounts (n : Nat) : Array Nat := (Array.replicate n 0).set! 0 1

/-- Histogram after `steps` independent steps, starting at zero. -/
def convolution (fs : List Factor) (steps : Nat) : Array Nat :=
  let n := productNorm fs
  Nat.iterate (convolutionStep n (translations fs)) steps (initialCounts n)

def scale : Int := 10 ^ 12

def signedCount (order countFive countSeven : Nat) : Int :=
  25 * countSeven - 7 * (order : Int) ^ 2 * countFive

def signedMinimum (order n : Nat) (five seven : Array Nat) : Int :=
  (List.range n).foldl (fun lower z => min lower (signedCount order five[z]! seven[z]!))
    (25 * (order : Int) ^ 7)

private theorem foldl_min_le_start {α : Type} (f : α → Int) (xs : List α) (start : Int) :
    xs.foldl (fun lower z => min lower (f z)) start ≤ start := by
  induction xs generalizing start with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (min start (f x))).trans (min_le_left ..)

private theorem foldl_min_le_value {α : Type} (f : α → Int) (xs : List α) (start : Int)
    {z : α} (hz : z ∈ xs) : xs.foldl (fun lower y => min lower (f y)) start ≤ f z := by
  induction xs generalizing start with
  | nil => simp at hz
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (foldl_min_le_start f xs (min start (f z))).trans (min_le_right ..)
    · exact ih (min start (f x)) hz

theorem signedMinimum_le (order n : Nat) (five seven : Array Nat) {z : Nat} (hz : z < n) :
    signedMinimum order n five seven ≤ signedCount order five[z]! seven[z]! :=
  foldl_min_le_value _ _ _ (List.mem_range.mpr hz)

structure Row where
  valid : Bool
  signedLower : Int

def romanovLowerFor (fs : List Factor) : Int :=
  scale / ((orbit fs).length * (weightDenominator fs : Int))

/-- The scaled bounds use Euclidean integer division, so this rounds down
even if the signed numerator is negative. -/
def row (fs : List Factor) : Row :=
  let n := productNorm fs
  let order := (orbit fs).length
  let step := convolutionStep n (translations fs)
  let five := Nat.iterate step 5 (initialCounts n)
  let seven := Nat.iterate step 2 five
  let signedMin := signedMinimum order n five seven
  let valid := orbitValid fs && (radices fs).prod == n &&
    five.toList.sum == order ^ 5 && seven.toList.sum == order ^ 7
  let weight := weightDenominator fs
  ⟨valid, signedMin * scale / (25 * (order : Int) ^ 7 * weight)⟩

theorem scale_pos : (0 : Int) < scale := by decide

/-- The scaled integer bound is sound for signed numerators as well. -/
theorem scaledFloor_le (numerator denominator : Int) (hd : 0 < denominator) :
    ((numerator * scale / denominator : Int) : ℝ) / (scale : ℝ) ≤
      (numerator : ℝ) / (denominator : ℝ) := by
  have hs' : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos
  have hd' : (0 : ℝ) < (denominator : ℝ) := by exact_mod_cast hd
  apply (div_le_div_iff₀ hs' hd').2
  exact_mod_cast Int.ediv_mul_le (numerator * scale) (ne_of_gt hd)

theorem romanovLowerFor_le (fs : List Factor) (ho : 0 < (orbit fs).length)
    (hw : 0 < weightDenominator fs) :
    ((romanovLowerFor fs : Int) : ℝ) / (scale : ℝ) ≤
      1 / ((orbit fs).length * (weightDenominator fs : ℝ)) := by
  have hd : (0 : Int) < (orbit fs).length * (weightDenominator fs : Int) :=
    mul_pos (by exact_mod_cast ho) (by exact_mod_cast hw)
  simpa [romanovLowerFor] using scaledFloor_le 1 _ hd

theorem row_signedLower_le (fs : List Factor) {z : Nat} (hz : z < productNorm fs)
    (ho : 0 < (orbit fs).length) (hw : 0 < weightDenominator fs) :
    ((row fs).signedLower : ℝ) / (scale : ℝ) ≤
      (signedCount (orbit fs).length (convolution fs 5)[z]! (convolution fs 7)[z]! : ℝ) /
        (25 * ((orbit fs).length : ℝ) ^ 7 * (weightDenominator fs : ℝ)) := by
  let order := (orbit fs).length
  let five := convolution fs 5
  let seven := convolution fs 7
  let denominator : Int := 25 * (order : Int) ^ 7 * weightDenominator fs
  let lower := signedMinimum order (productNorm fs) five seven
  change ((lower * scale / denominator : Int) : ℝ) / (scale : ℝ) ≤ _
  have hd : 0 < denominator := mul_pos
    (mul_pos (by decide) (pow_pos (by exact_mod_cast ho) _)) (by exact_mod_cast hw)
  have hd' : (0 : ℝ) < (denominator : ℝ) := by exact_mod_cast hd
  have hmin : lower ≤ signedCount order five[z]! seven[z]! :=
    signedMinimum_le _ _ _ _ hz
  have hmin' : (lower : ℝ) ≤ (signedCount order five[z]! seven[z]! : ℝ) := by
    exact_mod_cast hmin
  have bound := (scaledFloor_le lower denominator hd).trans
    ((div_le_div_iff_of_pos_right hd').2 hmin')
  simpa [denominator, order, five, seven] using bound

def smallRows : List Row := smallProducts.map row

def signedLower : Int := (smallRows.map Row.signedLower).sum

def romanovLower : Int := (smallProducts.map romanovLowerFor).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
set_option cbv.maxSteps 500000 in
theorem seven_romanovExact : romanovLower = 1398408571830 := by decide_cbv

theorem seven_romanovLower : 1398 * scale / 1000 < romanovLower := by
  rw [seven_romanovExact]
  decide

/-- The large computation: the two histograms for each squarefree product
and the resulting signed finite sum, using exact integer arithmetic. -/
private theorem seven_native :
    smallProducts.all (fun fs => productNorm fs ≤ normLimit && 0 < weightDenominator fs &&
      orbitValid fs) = true ∧
    smallRows.all Row.valid = true ∧ signedLower = 834579710064 := by
  native_decide

/-- Every enumerated product has norm within the cutoff, positive weight
denominator, and a valid orbit period. -/
theorem smallProducts_valid :
    smallProducts.all (fun fs => productNorm fs ≤ normLimit && 0 < weightDenominator fs &&
      orbitValid fs) = true :=
  seven_native.1

theorem seven_signedExact : signedLower = 834579710064 := seven_native.2.2

theorem seven_signedCertificate :
    smallRows.all Row.valid = true ∧
      834 * scale / 1000 < signedLower := by
  refine ⟨seven_native.2.1, ?_⟩
  rw [seven_signedExact]
  decide

theorem seven_signedLower : 834 * scale / 1000 < signedLower :=
  seven_signedCertificate.2

theorem sevenLocalCertificate :
    smallRows.all Row.valid = true ∧
      834 * scale / 1000 < signedLower ∧ 1398 * scale / 1000 < romanovLower :=
  ⟨seven_signedCertificate.1, seven_signedLower, seven_romanovLower⟩

theorem seven_real_bounds :
    (834 / 1000 : ℝ) < (signedLower : ℝ) / (scale : ℝ) ∧
      (1398 / 1000 : ℝ) < (romanovLower : ℝ) / (scale : ℝ) := by
  have hscale : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos
  constructor
  · apply (lt_div_iff₀ hscale).2
    have h : (834000000000 : ℝ) < (signedLower : ℝ) := by
      exact_mod_cast (show (834000000000 : Int) < signedLower from seven_signedLower)
    norm_num [scale] at ⊢
    exact h
  · apply (lt_div_iff₀ hscale).2
    have h : (1398000000000 : ℝ) < (romanovLower : ℝ) := by
      exact_mod_cast (show (1398000000000 : Int) < romanovLower from seven_romanovLower)
    norm_num [scale] at ⊢
    exact h

/-- The loss from the Romanov tail leaves the claimed signed margin. -/
theorem seven_tail_margin (signedPartial romanovPartial romanovTotal : ℝ)
    (hs : 834 / 1000 < signedPartial) (hp : 1398 / 1000 < romanovPartial)
    (ht : romanovTotal ≤ 1468 / 1000) :
    814 / 1000 < signedPartial - 7 / 25 * (romanovTotal - romanovPartial) := by
  linarith

def splitFiveOrderTwo : List Factor := [.split 5 3]
def splitFiveOrderFour : List Factor := [.split 5 2]
def inertNineOrderEight : List Factor := [.inert 3]

theorem six_small_orbits :
    orbit splitFiveOrderTwo = [1, 4] ∧
    orbit splitFiveOrderFour = [1, 3, 4, 2] ∧
    orbit inertNineOrderEight = [1, 4, 6, 7, 2, 8, 3, 5] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 250000 in
theorem six_small_histograms :
    convolution splitFiveOrderTwo 6 = #[20, 7, 15, 15, 7] ∧
    convolution splitFiveOrderFour 6 = #[820, 819, 819, 819, 819] ∧
    convolution inertNineOrderEight 6 =
      #[29128, 29127, 29127, 29127, 29127, 29127, 29127, 29127, 29127] := by decide_cbv

/-- In the order-two factor, the six-step probability is at least `7/64`.
In the other two factors it is at least `(1-(Q-1)^(-6))/Q`. -/
theorem six_small_counts :
    (∀ z : Fin 5, 7 ≤ (convolution splitFiveOrderTwo 6)[z.val]!) ∧
    (∀ z : Fin 5, 819 ≤ (convolution splitFiveOrderFour 6)[z.val]!) ∧
    (∀ z : Fin 9, 29127 ≤ (convolution inertNineOrderEight 6)[z.val]!) := by
  rw [six_small_histograms.1, six_small_histograms.2.1, six_small_histograms.2.2]
  decide

/-- The unit factor plus the three weighted six-step lower bounds. -/
theorem six_local_margin :
    (1118 / 1000 : ℝ) < 1 + 7 / 192 + (1 - 1 / 4 ^ 6) / 15 + (1 - 1 / 8 ^ 6) / 63 := by
  norm_num

/-- Weighted six-step margin at any choice of the three local residues. -/
theorem six_local_at (a b : Fin 5) (c : Fin 9) :
    (1118 / 1000 : ℝ) <
      1 + (convolution splitFiveOrderTwo 6)[a.val]! / (2 ^ 6 * 3 : ℝ) +
        (convolution splitFiveOrderFour 6)[b.val]! / (4 ^ 6 * 3 : ℝ) +
        (convolution inertNineOrderEight 6)[c.val]! / (8 ^ 6 * 7 : ℝ) := by
  have ha : (7 : ℝ) ≤ (convolution splitFiveOrderTwo 6)[a.val]! := by
    exact_mod_cast six_small_counts.1 a
  have hb : (819 : ℝ) ≤ (convolution splitFiveOrderFour 6)[b.val]! := by
    exact_mod_cast six_small_counts.2.1 b
  have hc : (29127 : ℝ) ≤ (convolution inertNineOrderEight 6)[c.val]! := by
    exact_mod_cast six_small_counts.2.2 c
  linarith

end GaussianLinnik.LocalCertificate
