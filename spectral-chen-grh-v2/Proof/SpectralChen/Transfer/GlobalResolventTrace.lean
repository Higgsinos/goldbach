import SpectralChen.Transfer.GlobalResolventReflect
import SpectralChen.Reflection.GlobalOrderedActual

noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open Finset

variable {N u : ℕ} {P J : List ℕ}

theorem trace_residue (hnd : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) :
    bits N J (residue N u) = Cell.residue N J.prod u := by
  induction J with
  | nil =>
    rw [Cell.residue,List.prod_nil,ite_eq_left (Subsingleton.elim _ _)]
    rfl
  | cons p J ih =>
    obtain ⟨hn,hJ⟩ := List.nodup_cons.mp hnd
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    have ha' : ∀ r ∈ J, ¬r ∣ N := fun r h => ha r (List.mem_cons_of_mem p h)
    have hc := head_coprime (hp p List.mem_cons_self) hn hp'
    change hit N p (residue N u) * bits N J (residue N u) = _
    rw [ih hJ hp' ha', List.prod_cons]
    have hh : u % p = N % p ↔ N ≡ u [MOD p] := eq_comm
    simp only [Cell.residue,hit,residue,ite_eq_right (ha p List.mem_cons_self),
      ZMod.natCast_eq_natCast_iff,← Nat.modEq_and_modEq_iff_modEq_mul hc,hh]
    by_cases h : N ≡ u [MOD p] <;> by_cases h' : N ≡ u [MOD J.prod] <;> simp [h,h']

theorem g_totient (hnd : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p) :
    (J.map g).prod = 1/(J.prod.totient:ℝ) := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hn,hJ⟩ := List.nodup_cons.mp hnd
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    have hp₀ := hp p List.mem_cons_self
    have hc := head_coprime hp₀ hn hp'
    rw [List.map_cons,List.prod_cons,List.prod_cons,Nat.totient_mul hc,
      Nat.totient_prime hp₀,Nat.cast_mul,Nat.cast_sub hp₀.one_lt.le,Nat.cast_one,ih hJ hp']
    simp [g,mul_comm]

theorem conditional_hits (hP : P.Nodup) (hnd : J.Nodup) (hJ : J ⊆ P)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    conditional P u (bits N J) = Cell.reference J.prod u := by
  have he : conditional P u (bits N J) = independent P (bits (N*u) J) := by
    change independent P (fun ω => bits N J (killed u ω)) = _
    apply congrArg (independent P)
    funext ω
    unfold bits
    congr 1
    exact List.map_congr_left fun p h => killed_hit (hp p h) N u ω
  rw [he,Cell.reference]
  by_cases h : ∀ p ∈ J, ¬p ∣ u
  · have hnu : ∀ p ∈ J, ¬p ∣ N*u := fun p h' hd =>
      h p h' (((hp p h').dvd_mul.mp hd).resolve_left (ha p h'))
    have hc : u.Coprime J.prod :=
      list_coprime fun p h' => ((hp p h').coprime_iff_not_dvd.mpr (h p h')).symm
    rw [ite_eq_left hc,independent_hits hP hnd hJ hnu,g_totient hnd hp]
  push Not at h
  obtain ⟨p,hp',hd⟩ := h
  have hpd : p ∣ J.prod := List.dvd_prod hp'
  have hnc : ¬ u.Coprime J.prod := fun hc =>
    (hp p hp').ne_one ((hc.of_dvd_left hd).eq_one_of_dvd hpd)
  have hz : bits (N*u) J = 0 := by
    funext ω
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p,hp',ite_eq_left (dvd_mul_of_dvd_right hd N)⟩
  rw [hz,map_zero,ite_eq_right hnc]

theorem reflected_trace {c : Cell} {N : ℕ} {P J : List ℕ}
    (hP : (P ++ seven).Nodup) (hnd : J.Nodup) (hJ : J ⊆ P ++ seven)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    (reflection c N - reflectedRef c N P) (bits N J) =
      (c.L N (Cell.residue N J.prod) - c.L N (Cell.reference J.prod)) / ((N:ℝ)/6) := by
  rw [LinearMap.sub_apply,reflection_eq,sub_div]
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Cell.L,trace_residue hnd hp ha,conditional_hits hP hnd hJ hp ha,
    div_mul_eq_mul_div,Finset.sum_div]

end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.reflected_trace
