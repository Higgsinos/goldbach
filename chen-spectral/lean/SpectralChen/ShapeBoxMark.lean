import SpectralChen.ShapeBoxProfiles

/-!
# Marking one prime of a compact row

Each prime can be the marked prime. The factor reciprocal to the
number of factors removes this multiplicity on squarefree rows. A
spurious term forces the marked large prime to divide the tail.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

def δ (i : ℕ) := 1/((i:ℝ)+2)
theorem δ_pos (i : ℕ) : 0 < δ i := by unfold δ; positivity
theorem δ_le (i : ℕ) : δ i ≤ 4/5 := by
  rw [δ,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) i]

variable {i N m p u : ℕ} {F : Form} {C : ℝ}

theorem rough (hN : 2 ≤ N) (hp : 0 < p) :
    δ i ≤ len N p ↔ (N:ℝ) ^ δ i ≤ p := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hq : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [len,le_div_iff₀ (log_pos hn),mul_comm,rpow_def_of_pos (by linarith),← log_le_log_iff (exp_pos _) hq,log_exp]

def Good (i N u : ℕ) : Prop :=
  u.primeFactorsList.Nodup ∧ 1 ≤ u.primeFactorsList.length ∧
    u.primeFactorsList.length ≤ i ∧ ∀ p ∈ u.primeFactorsList, δ i ≤ len N p

def coeff (i N : ℕ) (F : Form) (x : ℝ) (u : ℕ) :=
  if Good i N u then F (x :: lengths N u) / ((u.primeFactorsList.length:ℝ)+1) else 0

def Bad (i N m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (N:ℝ)^δ i ≤ p ∧ p^2 ∣ m

theorem coeff_size (hf : Control F (i+1) C) {x : ℝ} (hx : 0 ≤ x) (u : ℕ) :
    |coeff i N F x u| ≤ C := by
  unfold coeff
  split
  next h =>
    have hn : (x::lengths N u).length ≤ i+1 := by
      rw [List.length_cons]
      exact Nat.succ_le_succ ((lengths_size N u).trans h.2.2.1)
    have hp : ∀ t ∈ x::lengths N u, 0 ≤ t := by
      rw [List.forall_mem_cons]
      exact ⟨hx,lengths_nonneg⟩
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < u.primeFactorsList.length+1)]
    exact (div_le_self (abs_nonneg _) (by simp)).trans (hf.size _ hn hp)
  simpa using zero_le_one.trans hf.pos

theorem coeff_good {x : ℝ} (h : coeff i N F x u ≠ 0) : Good i N u := by
  by_contra he
  exact h (by simp [coeff,he])

theorem Good.large (h : Good i N u) (hN : 2 ≤ N) : (N:ℝ)^δ i ≤ u := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.2.1)
  have hu : u ≠ 0 := by rintro rfl; simp at hp
  have hq := (Nat.mem_primeFactorsList hu).mp hp
  exact ((rough hN hq.1.pos).mp (h.2.2.2 p hp)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hq.2))

theorem mark (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    m.primeFactorsList.Perm (p :: (m/p).primeFactorsList) := by
  have hq := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
  simpa only [Nat.mul_div_cancel' hd,Nat.primeFactorsList_prime hp,List.singleton_append]
    using Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne'

theorem active_row (hN : 2 ≤ N) (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m)
    (hr : δ i ≤ len N p) (hu : Good i N (m/p)) :
    m.primeFactorsList.length ≤ i+1 ∧
    (∀ q ∈ m.primeFactorsList, δ i ≤ len N q) ∧
    (compactRow i N m ∧ ¬m.Prime ∨ Bad i N m) := by
  have he := mark hm hp hd
  have hl : m.primeFactorsList.length = (m/p).primeFactorsList.length + 1 := he.length_eq
  have hk := hu.2.2.1
  have ht := hu.2.1
  have hy : m.primeFactorsList.length ≤ i+1 := by omega
  have hs (q) (hq : q ∈ m.primeFactorsList) : δ i ≤ len N q := by
    rcases List.mem_cons.mp (he.mem_iff.mp hq) with rfl|h
    · exact hr
    exact hu.2.2.2 _ h
  refine ⟨hy,hs,?_⟩
  by_cases hx : p ∈ (m/p).primeFactorsList
  · right
    have hq := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
    obtain ⟨a,ha⟩ := ((Nat.mem_primeFactorsList hq.ne').mp hx).2
    refine ⟨p,hp,(rough hN hp.pos).mp hr,a,?_⟩
    rw [sq,mul_assoc,← ha,Nat.mul_div_cancel' hd]
  · left
    refine ⟨⟨he.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx,hu.1⟩),hy,hs⟩,?_⟩
    rw [prime_iff_length]
    omega

theorem marked_row (hm : 0 < m) (hc : compactRow i N m) (hn : ¬m.Prime)
    (hp : p.Prime) (hd : p ∣ m) :
    Good i N (m/p) ∧ (len N p :: lengths N (m/p)).Perm (lengths N m) := by
  have he := mark hm hp hd
  have hl : m.primeFactorsList.length = (m/p).primeFactorsList.length + 1 := he.length_eq
  have hu := (List.nodup_cons.mp (he.nodup_iff.mp hc.1)).2
  have ht := hc.2.1
  rw [prime_iff_length] at hn
  refine ⟨⟨hu,by omega,by omega,fun q hq =>
    hc.2.2 q (he.mem_iff.mpr (List.mem_cons_of_mem _ hq))⟩,?_⟩
  simp only [lengths,hc.1.dedup,hu.dedup]
  exact (he.map _).symm

theorem primes_compact (hN : 1024 ≤ N) (hm : m ∈ center N) (hp : m.Prime) :
    compactRow i N m := by
  unfold compactRow
  rw [Nat.primeFactorsList_prime hp]
  simp only [List.nodup_singleton,List.length_singleton,List.mem_singleton,true_and]
  exact ⟨by omega,fun _ h => h ▸ (δ_le i).trans (center_log hN hm)⟩

end SpectralChen.ShapeBox
