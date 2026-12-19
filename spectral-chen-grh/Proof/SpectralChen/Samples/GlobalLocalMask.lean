import SpectralChen.Samples.GlobalLocalBand
import SpectralChen.Prime.GlobalPrimeHits

/-! Unequal-residue multipliers on a squarefree part of a modulus. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Finset DirichletCharacter SpectralChen.Resolvent
open scoped Classical

variable {N d p : ℕ} {I : List ℕ} {w : ℕ → ℝ} {M ε : ℝ}

def masked (N : ℕ) (I : List ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  w n * prefixMask N I (SpectralChen.Resolvent.residue N n)

theorem mask_empty (N : ℕ) (w : ℕ → ℝ) : masked N [] w = w := by
  ext n
  simp [masked,prefixMask]

theorem mask_rec (N p : ℕ) (I : List ℕ) (w : ℕ → ℝ) {n : ℕ} (hn : n < N) :
    masked N (p::I) w n = masked N I (if p ∣ N then w else off N p w) n := by
  have he : n % p = N % p ↔ p ∣ N-n := Nat.modEq_iff_dvd' hn.le
  unfold masked
  by_cases hd : p ∣ N
  · simp [hd,prefixMask,SignedStep.extend,hit]
  · by_cases hu : p ∣ N-n <;> simp [prefixMask,SignedStep.extend,hit,hd,SpectralChen.Resolvent.residue,he,hu,off]

theorem Band.congr {w' : ℕ → ℝ} (h : Band N d w M ε) (he : ∀ n < N, w' n = w n) :
    Band N d w' M ε := by
  intro χ
  have eq : transform N w' χ = transform N w χ :=
    sum_congr rfl fun n hn => by rw [he n (mem_range.mp hn)]
  rw [eq]
  exact h χ

theorem Band.factor [NeZero d] (h : Band N (p*d) w M ε) (hw : Support N (p*d) w)
    (hc : p.Coprime d) (hp : Nat.Prime p) (ho : 3 ≤ p) (he : 0 ≤ ε) :
    Band N d (if p ∣ N then w else off N p w)
      ((if p ∣ N then 1 else 1-g p)*M) (2*(1-g p)*ε) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases ha : p ∣ N
  · rw [ite_eq_left ha,ite_eq_left ha,one_mul]
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast ho
    have hg : g p ≤ 1/2 := by
      unfold g
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact (h.restrict hw).widen (by linarith only [mul_le_mul_of_nonneg_right hg he])
  · rw [ite_eq_right ha,ite_eq_right ha]
    exact h.exclude hw hc (hp.coprime_iff_not_dvd.mpr ha).symm hp

theorem Band.mask [NeZero d] (hd : I.Nodup)
    (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (he : 0 ≤ ε) (h : Band N (I.prod*d) w M ε) (hw : Support N (I.prod*d) w) :
    Band N d (masked N I w) (prob N I * M) (2^I.length * v I * ε) := by
  induction I generalizing w M ε with
  | nil =>
    simp only [List.prod_nil,one_mul] at h
    simpa [mask_empty,prob,independent,prefixMask,v] using h
  | cons p I ih =>
    obtain ⟨hpn,hi⟩ := List.nodup_cons.mp hd
    obtain ⟨hprime,ho,hp1⟩ := hp p List.mem_cons_self
    have hp' := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hp2 := head_coprime hprime hpn (fun q hq => (hp' q hq).1)
    have hI := list_primes_pos (J:=I) fun q hq => (hp' q hq).1
    have : NeZero (I.prod*d) := ⟨(Nat.mul_pos hI (NeZero.pos _)).ne'⟩
    rw [List.prod_cons,mul_assoc] at h hw
    have hb := h.factor hw (Nat.coprime_mul_iff_right.mpr ⟨hp2,hp1⟩) hprime ho he
    have hv : 0 ≤ 2*(1-g p)*ε :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (g_pos ho).2.le)) he
    have hs : Support N (I.prod*d) (if p ∣ N then w else off N p w) := by
      split
      · exact hw.drop
      · exact hw.exclude
    have hu := ih hi hp' hv hb hs
    rw [prob_cons hd,List.length_cons,pow_succ,v]
    rw [show (if p ∣ N then 1 else 1-g p)*prob N I*M =
        prob N I * ((if p ∣ N then 1 else 1-g p)*M) by ring,
      show 2^I.length*2*((1-g p)*v I)*ε = 2^I.length*v I*(2*(1-g p)*ε) by ring]
    exact hu.congr fun _ hn => mask_rec N p I w hn

/-- Normalized progression reading, with no loss 1/v for the prefix. -/
theorem Band.masked_ap [NeZero d] (hd : I.Nodup)
    (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (he : 0 ≤ ε) (h : Band N (I.prod*d) w M ε) (hw : Support N (I.prod*d) w)
    (hc : N.Coprime d) :
    |ap N d (masked N I w) - prob N I * M / d.totient| ≤ 2^I.length * v I * ε :=
  (Band.mask hd hp he h hw).ap_bound hc

#print axioms Band.masked_ap
end SpectralChen.Intervals.Rows.Quadratic.Local
