import SpectralChen.DivisorMoments
import SpectralChen.Concrete
import Mathlib.Data.Nat.Totient

/-!
# Ordered pairs of moduli on the fixed reflection graph

The first formula groups a compact weight by the residue condition on
its reflected coordinate. The second formula expands both factors.
Only the second modulus is needed as a progression modulus.
-/

noncomputable section
namespace SpectralChen.Matrix
open Wave Wave.Cut
open scoped Classical

abbrev Sample := ℕ → ℕ → ℝ

def bracket (f g : Sample) (N : ℕ) : ℝ :=
  pairMean N (H N) (fun m y => f N m * g N y)

lemma reflect_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ center N, f m (N-m)) = ∑ m ∈ center N, f (N-m) m := by
  refine Finset.sum_bij' (fun m _ => N-m) (fun m _ => N-m)
    (fun _ hm => reflect_center hm) (fun _ hm => reflect_center hm) ?_ ?_ ?_
  · exact fun _ hm => Nat.sub_sub_self (mem_center.mp hm).1.le
  · exact fun _ hm => Nat.sub_sub_self (mem_center.mp hm).1.le
  · intro m hm
    rw [Nat.sub_sub_self (mem_center.mp hm).1.le]

theorem bracket_swap (f g : Sample) (N : ℕ) : bracket f g N = bracket g f N := by
  unfold bracket pairMean
  rw [reflect_sum N (fun m y => f N m * g N y)]
  simp only [mul_comm]

lemma center_nonzero {N m : ℕ} (hm : m ∈ center N) : m ≠ 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_center.mp hm
  omega

structure Band where
  fst : Cut
  snd : Cut

namespace Band
def size (b : Band) : ℝ := b.fst.stop + b.snd.stop
def weight (b : Band) : Sample := fun N m => b.fst.read N m * b.snd.read N m
def cf (b : Band) (N q : ℕ) : ℝ := b.fst.coeff b.snd N q

def mods (b : Band) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ q.Coprime N ∧ len N q < b.size)

theorem mem {b : Band} {N q : ℕ} :
    q ∈ b.mods N ↔ (1 ≤ q ∧ q ≤ N) ∧ (Squarefree q ∧ q.Coprime N ∧ len N q < b.size) := by
  simp [mods]

theorem cf_bound (b : Band) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N q : ℕ,
    |b.cf N q| ≤ C * (q.divisors.card : ℝ)^2 := coeff_bound _ _

theorem support (b : Band) {N m q : ℕ} (hm : m ∈ center N) (hd : q ∈ m.divisors)
    (hn : b.cf N q ≠ 0) : q ∈ b.mods N := by
  obtain ⟨hs,ht⟩ := coeff_support hn
  obtain ⟨hlt,_,_,hc⟩ := mem_center.mp hm
  have hdv := Nat.dvd_of_mem_divisors hd
  exact mem.mpr ⟨⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (center_nonzero hm)) hdv).trans hlt.le⟩,
      hs,hc.of_dvd_left hdv,ht⟩

theorem expand (b : Band) {N m : ℕ} (hm : m ∈ center N) :
    b.weight N m = ∑ q ∈ b.mods N, if q ∣ m then b.cf N q else 0 := by
  rw [← Finset.sum_filter,weight,read_mul]
  symm
  apply Finset.sum_subset
  · exact fun q hq => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, center_nonzero hm⟩
  intro q hd hn
  by_contra h
  apply hn
  exact Finset.mem_filter.mpr ⟨b.support hm hd h,Nat.dvd_of_mem_divisors hd⟩

def AB : Band := ⟨pA,pB⟩
def UV : Band := ⟨pU,pV⟩
def UU : Band := ⟨pU,pU⟩
def AA : Band := ⟨pA,pA⟩
def BB : Band := ⟨pB,pB⟩
def VV : Band := ⟨pV,pV⟩

theorem sizes :
    AB.size = 1/2 - gap ∧ UV.size = 1/2 - gap ∧
    UU.size ≤ 1/2 - gap ∧ AA.size ≤ 1/2 - gap ∧
    BB.size < 1 ∧ VV.size < 1 ∧ 0 < gap := by
  norm_num [size,AB,UV,UU,AA,BB,VV,pA,pB,pU,pV,linear,a,b,c,e,gap]

theorem actual {N m : ℕ} (hm : m ∈ center N) :
    AB.weight N m = (reflectedWaves N).F m ∧
    UV.weight N m = (reflectedWaves N).U m * (reflectedWaves N).V m ∧
    UU.weight N m = (reflectedWaves N).U m ^ 2 ∧
    AA.weight N m = (reflectedWaves N).A m ^ 2 ∧
    BB.weight N m = (reflectedWaves N).B m ^ 2 ∧
    VV.weight N m = (reflectedWaves N).V m ^ 2 := by
  have h := center_nonzero hm
  simp [weight,AB,UV,UU,AA,BB,VV,WaveData.F,reflectedWaves,readA N h,readB N h,
    readU N h,readV N h,sq]

end Band

/-- One coefficient in the progression expansion. -/
def progression (f : Sample) (N q : ℕ) : ℝ :=
  ∑ m ∈ center N, if q ∣ N-m then f N m else 0

theorem by_modulus (f : Sample) (b : Band) (N : ℕ) :
    bracket f b.weight N =
      (∑ q ∈ b.mods N, b.cf N q * progression f N q) / H N := by
  unfold bracket pairMean
  congr 1
  simp only [progression,Finset.mul_sum]
  rw [Finset.sum_comm (s := b.mods N)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [b.expand (reflect_center hm),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  split <;> simp [mul_comm]

/-- The exact double divisor count in the central unit interval. -/
def intersections (N l q : ℕ) : ℕ :=
  ((center N).filter fun m => l ∣ m ∧ q ∣ N-m).card

theorem inter_coprime {N l q : ℕ} (h : 0 < intersections N l q) : l.Coprime q := by
  obtain ⟨m,hm⟩ := Finset.card_pos.mp h
  obtain ⟨hc,hl,hq⟩ := Finset.mem_filter.mp hm
  have ht := mem_center.mp hc
  have hv : m.Coprime (N-m) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpy
    have hd := Nat.dvd_add hpm hpy
    rw [Nat.add_sub_of_le ht.1.le] at hd
    exact hp.not_dvd_one (ht.2.2.2.symm.gcd_eq_one ▸ Nat.dvd_gcd hd hpm)
  exact (hv.of_dvd_left hl).of_dvd_right hq

theorem prog_product (a : Band) (N q : ℕ) :
    progression a.weight N q =
      ∑ l ∈ a.mods N, a.cf N l * (intersections N l q : ℝ) := by
  unfold progression
  trans ∑ m ∈ center N, ∑ l ∈ a.mods N, if l ∣ m ∧ q ∣ N-m then a.cf N l else 0
  · refine Finset.sum_congr rfl fun m hm => ?_
    by_cases h : q ∣ N-m
    · simp [h,a.expand hm]
    · simp [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem by_pair (a b : Band) (N : ℕ) :
    bracket a.weight b.weight N =
      (∑ q ∈ b.mods N, b.cf N q *
        ∑ l ∈ a.mods N, a.cf N l * (intersections N l q : ℝ)) / H N := by
  rw [by_modulus]
  simp_rw [prog_product]

end SpectralChen.Matrix
