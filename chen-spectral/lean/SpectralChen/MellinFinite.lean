import SpectralChen.MellinNet

/-! # Exact integration of arbitrary finite scalar weights on the divisor lattice -/
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix MeasureTheory Filter

structure Realizes (b : Band) (f g : ℝ → ℂ) : Prop where
  first : Transform b.fst f
  second : Transform b.snd g
  size : b.size ≤ 1

variable {b c : Band} {f g u v : ℝ → ℂ} {N : ℕ}

lemma Realizes.weight_integrable (h : Realizes b f g) : Integrable (weight f g) planar :=
  h.first.integrable.mul_prod h.second.integrable

lemma Realizes.atom (h : Realizes b f g) (hn : 1 < N) (d : ℕ) :
    Integrable (Mellin.atom f g N d) planar :=
  atom_integrable h.first.toDecay h.second.toDecay hn d

lemma Realizes.extract (h : Realizes b f g) (hn : 1 < N) (S : Primes) (d : ℕ)
    (hd : d ∈ (modulus N S).divisors) :
    twice (Mellin.atom f g N d) = (b.cf N d : ℂ) :=
  coefficient h.first h.second hn (sf_dvd (modulus_sf N S) hd)

theorem Realizes.eval_one (h : Realizes b f g) (hn : 1 < N)
    (S : Primes) (hs : b.mods N ⊆ (modulus N S).divisors) (w : ℕ → ℂ) :
    twice (fun x => weight f g x *
      ∑ d ∈ (modulus N S).divisors, w d * block N d x) =
      ∑ d ∈ b.mods N, w d * (b.cf N d:ℂ) := by
  let M := (modulus N S).divisors
  let W (d : ℕ) (x : Plane) := w d * Mellin.atom f g N d x
  have hi (d : ℕ) (_ : d ∈ M) : Integrable (W d) planar := (h.atom hn d).const_mul _
  have he (x : Plane) : weight f g x * (∑ d ∈ M, w d*block N d x) = ∑ d ∈ M, W d x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change twice (fun x => weight f g x * ∑ d ∈ M, w d * block N d x) = _
  simp_rw [he]
  rw [twice_sum M hi]
  refine Eq.trans (b := ∑ d ∈ M, w d * (b.cf N d:ℂ)) ?_ ?_
  · apply Finset.sum_congr rfl
    intro d hd
    unfold W
    rw [twice_mul,h.extract hn S d hd]
  · exact (Finset.sum_subset hs (fun d hd hnd => by simp [outside hn h.size hd hnd])).symm

theorem Realizes.eval_two (h : Realizes b f g) (j : Realizes c u v) (hn : 1 < N)
    (S : Primes) (hs : b.mods N ⊆ (modulus N S).divisors)
    (ht : c.mods N ⊆ (modulus N S).divisors) (w : ℕ → ℕ → ℂ) :
    four (fun x => twiceWeight f g u v x *
      ∑ q ∈ (modulus N S).divisors, ∑ l ∈ (modulus N S).divisors,
        w q l * (block N l x.1 * block N q x.2)) =
      ∑ q ∈ c.mods N, ∑ l ∈ b.mods N, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ)) := by
  let M := (modulus N S).divisors
  let W (q l : ℕ) (x : Four) := w q l *
    (Mellin.atom f g N l x.1 * Mellin.atom u v N q x.2)
  have hi (q l : ℕ) (_ : l ∈ M) : Integrable (W q l) fourfold :=
    ((h.atom hn l).mul_prod (j.atom hn q)).const_mul _
  have ho (q : ℕ) (_ : q ∈ M) : Integrable (fun x => ∑ l ∈ M, W q l x) fourfold :=
    integrable_finsetSum M (hi q)
  have he (x : Four) : twiceWeight f g u v x * (∑ q ∈ M, ∑ l ∈ M,
      w q l * (block N l x.1 * block N q x.2)) = ∑ q ∈ M, ∑ l ∈ M, W q l x := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => ?_
    unfold W twiceWeight Mellin.atom
    ring
  change four (fun x => twiceWeight f g u v x * ∑ q ∈ M, ∑ l ∈ M,
      w q l * (block N l x.1 * block N q x.2)) = _
  simp_rw [he]
  rw [four_sum M ho]
  refine Eq.trans (b := ∑ q ∈ M, ∑ l ∈ M, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ))) ?_ ?_
  · apply Finset.sum_congr rfl
    intro q hq
    rw [four_sum M (hi q)]
    apply Finset.sum_congr rfl
    intro l hl
    unfold W
    rw [four_mul,four_split,h.extract hn S l hl,j.extract hn S q hq]
  · symm
    refine Eq.trans (b := ∑ q ∈ c.mods N, ∑ l ∈ M, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ))) ?_ ?_
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_subset hs
        (fun _ hd hnd => by simp [outside hn h.size hd hnd])
    · exact Finset.sum_subset ht (fun _ hd hnd => by simp [outside hn j.size hd hnd])

end SpectralChen.Mellin
