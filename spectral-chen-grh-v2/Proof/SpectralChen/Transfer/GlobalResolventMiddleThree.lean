import SpectralChen.Transfer.GlobalResolventMiddleInput
import SpectralChen.Transfer.GlobalResolventTrace
import SpectralChen.Transfer.GlobalResolventMiddleTarget

/-! For an active 3 the complement of one unit class consists of the
other unit class. Its reference weight is exactly 1/φ(3d). -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open Real Finset SignedStep

variable {c : Cell} {N d u : ℕ} {P J : List ℕ}

def other (N d : ℕ) := N + d * (d * N)

theorem other_mod : other N d ≡ N [MOD d] := by
  change other N d % d = _
  simp [other,Nat.add_mod]

theorem other_three (hd : ¬ 3 ∣ d) : other N d % 3 = (N % 3 + N % 3) % 3 := by
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  have h : d%3 = 1 ∨ d%3 = 2 := by omega
  rw [other,Nat.add_mod,Nat.mul_mod,Nat.mul_mod d N 3]
  rcases h with h|h <;> rw [h] <;> omega

theorem other_coprime (hn : ¬ 3 ∣ N) (hd : Nat.Coprime 3 d) (hc : N.Coprime d) :
    (other N d).Coprime (3*d) := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · apply Nat.Coprime.symm
    rw [Nat.prime_three.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero,
      other_three (Nat.prime_three.coprime_iff_not_dvd.mp hd)]
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  · apply Nat.Coprime.symm
    change Nat.gcd d (other N d) = 1
    rw [Nat.gcd_rec,show other N d % d = N % d from other_mod,← Nat.gcd_rec]
    exact hc.symm

theorem three_residue (hn : ¬ 3 ∣ N) (hd : Nat.Coprime 3 d) (hu : ¬ 3 ∣ u) :
    Cell.residue N d u - Cell.residue N (3*d) u = Cell.residue (other N d) (3*d) u := by
  have he : other N d ≡ u [MOD d] ↔ N ≡ u [MOD d] :=
    ⟨fun h => other_mod.symm.trans h,fun h => other_mod.trans h⟩
  have he' : other N d ≡ u [MOD 3] ↔ ¬ N ≡ u [MOD 3] := by
    unfold Nat.ModEq
    rw [other_three (Nat.prime_three.coprime_iff_not_dvd.mp hd)]
    rw [Nat.dvd_iff_mod_eq_zero] at hu hn
    rcases show N%3 = 1 ∨ N%3 = 2 by omega with h|h <;> rw [h] <;> omega
  simp only [Cell.residue,ZMod.natCast_eq_natCast_iff,
    ← Nat.modEq_and_modEq_iff_modEq_mul hd,he,he']
  by_cases hx : N ≡ u [MOD d] <;> by_cases hy : N ≡ u [MOD 3] <;> simp [hx,hy]

theorem three_reference (hd : Nat.Coprime 3 d) (hu : ¬ 3 ∣ u) :
    Cell.reference d u - Cell.reference (3*d) u = Cell.reference (3*d) u := by
  have he : Nat.Coprime u 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hu).symm
  have hh : Nat.Coprime u (3*d) ↔ Nat.Coprime u d := by
    rw [Nat.coprime_mul_iff_right, and_iff_right he]
  by_cases h : Nat.Coprime u d
  · rw [Cell.reference,Cell.reference,if_pos h,if_pos (hh.mpr h),
      Nat.totient_mul hd,Nat.totient_prime Nat.prime_three]
    norm_num
    ring
  · rw [Cell.reference,Cell.reference,if_neg h,if_neg (mt hh.mp h),sub_zero]

theorem sample_three (hz : 3 ≤ c.z) (hy : c.Z ≤ c.Y-c.h)
    {i : Cell.Triple} (hi : i ∈ c.sample N) : ¬ 3 ∣ Cell.prod i := by
  have h : 3 ∣ Cell.P c.z :=
    Finset.dvd_prod_of_mem (fun x : ℕ => x) (s:=Cell.primes c.z)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
        (by exact_mod_cast hz : ((3:ℕ):ℝ) ≤ c.z))),Nat.prime_three,le_rfl⟩)
  exact Nat.prime_three.coprime_iff_not_dvd.mp
    (((c.sample_unit (by linarith) hy hi).2.of_dvd_right (dvd_mul_of_dvd_right h 2)).symm)

theorem three_trace (hz : 3 ≤ c.z) (hy : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hnd : (3::J).Nodup) (hJ : 3::J ⊆ P ++ seven)
    (hp : ∀ p ∈ 3::J, Nat.Prime p) (ha : ∀ p ∈ 3::J, ¬p ∣ N) :
    restrictBy (reflection c N - reflectedRef c N P) (prefixMask N [3]) (bits N J) =
      (c.L N (Cell.residue (other N J.prod) (3*J.prod)) -
        c.L N (Cell.reference (3*J.prod))) / ((N:ℝ)/6) := by
  have hd := head_coprime Nat.prime_three (List.nodup_cons.mp hnd).1
    (fun p hm => hp p (List.mem_cons_of_mem 3 hm))
  have hsub : J ⊆ 3::J := fun _ h => List.mem_cons_of_mem _ h
  have he : (fun ω => prefixMask N [3] ω * bits N J ω) = bits N J - bits N (3::J) := by
    funext ω
    simp only [prefixMask,extend,bits,List.map_cons,List.prod_cons,Pi.sub_apply]
    ring
  rw [restrictBy_apply,he,map_sub,reflected_trace hP (List.nodup_cons.mp hnd).2
    (List.Subset.trans hsub hJ) (fun p hm => hp p (hsub hm)) (fun p hm => ha p (hsub hm)),
    reflected_trace hP hnd hJ hp ha, List.prod_cons,← sub_div]
  congr 1
  simp only [Cell.L,← sum_sub_distrib]
  refine sum_congr rfl fun a h => ?_
  have hu := sample_three hz hy h
  rw [← three_residue (ha 3 List.mem_cons_self) hd hu]
  linarith only [congrArg (fun x : ℝ => c.density N a * x) (three_reference hd hu)]

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.three_trace
