import Second.Frames.GroupedPairBound
import Second.Frames.HalfRectangles

/-! Explicit base moments for the only two nonzero complete mask blocks,
namely 3 and 15. Every nonprincipal coordinate is charged its own prime. -/
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)

def localConductor {p : ℕ} (χ : DirichletCharacter ℂ p) : ℕ := if χ=1 then 1 else p

theorem localConductor_pos {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) : 0<localConductor χ := by
  unfold localConductor
  split_ifs <;> exact (by first | decide | exact NeZero.pos p)

theorem conductor_dvd_local {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) : χ.conductor∣localConductor χ := by
  unfold localConductor
  by_cases h : χ=1
  · rw [ite_eq_left h,h,conductor_one]
  · rw [ite_eq_right h]; exact χ.conductor_dvd_level

theorem tensor_conductor_dvd_product {k l : ℕ} [NeZero k] [NeZero l] [NeZero (k*l)]
    (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ l) :
    (tensor ψ χ).conductor∣localConductor ψ*localConductor χ := by
  unfold tensor
  refine (conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd ?_ ?_)
  · rw [conductor_changeLevel]
    exact dvd_mul_of_dvd_left (conductor_dvd_local ψ) _
  · rw [conductor_changeLevel]
    exact dvd_mul_of_dvd_right (conductor_dvd_local χ) _

theorem sum_principal {p : ℕ} [NeZero p] (a b : ℝ) :
    (∑ χ : DirichletCharacter ℂ p,if χ=1 then a else b)=a+((p.totient:ℝ)-1)*b := by
  rw [←add_sum_erase _ _ (mem_univ (1:DirichletCharacter ℂ p)),ite_eq_left rfl]
  have he : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,if χ=1 then a else b)=
      ∑ _χ∈(univ : Finset (DirichletCharacter ℂ p)).erase 1,b := by
    apply sum_congr rfl
    intro χ hχ
    rw [ite_eq_right (mem_erase.mp hχ).1]
  rw [he,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
  have hc : Fintype.card (DirichletCharacter ℂ p)=p.totient := by
    rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [hc,Nat.cast_sub (Nat.totient_pos.mpr (NeZero.pos p)),Nat.cast_one]

theorem base_moment3 {B J : ℝ} (hB : 0≤B) (hJ : 0≤J) (i : ℕ) :
    (∑ ψ : DirichletCharacter ℂ 3,(B+J*log (ψ.conductor:ℝ))^i)≤
      B^i+(B+J*log 3)^i := by
  calc
    _ ≤ ∑ ψ : DirichletCharacter ℂ 3,(if ψ=1 then B^i else (B+J*log 3)^i) := by
      apply sum_le_sum
      intro ψ hψ
      by_cases h : ψ=1
      · simp [h,conductor_one]
      · rw [ite_eq_right h]
        have hl : ψ.conductor≤3 := Nat.le_of_dvd (by decide) ψ.conductor_dvd_level
        have hp : 0<ψ.conductor := Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level (by decide)
        have hlog := log_le_log (by exact_mod_cast hp : (0:ℝ)<ψ.conductor) (by exact_mod_cast hl : (ψ.conductor:ℝ)≤3)
        exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _)))
          (add_le_add_right (mul_le_mul_of_nonneg_left hlog hJ) B) _
    _ = _ := by rw [sum_principal,show Nat.totient 3=2 by decide]; norm_num

theorem base_moment15 {B J : ℝ} (hB : 0≤B) (hJ : 0≤J) (i : ℕ) :
    (∑ ψ : DirichletCharacter ℂ 15,(B+J*log (ψ.conductor:ℝ))^i)≤
      B^i+(B+J*log 3)^i+3*(B+J*log 5)^i+3*(B+J*log 15)^i := by
  let E := pairCharacters (k:=3) (l:=5) (by decide)
  have hh : (∑ ψ : DirichletCharacter ℂ 15,(B+J*log (ψ.conductor:ℝ))^i)=
      ∑ ψ : DirichletCharacter ℂ 3,∑ χ : DirichletCharacter ℂ 5,(B+J*log ((tensor ψ χ).conductor:ℝ))^i :=
    (complete_pair_sum (k:=3) (l:=5) (by decide) _).symm
  rw [hh]
  calc
    _ ≤ ∑ ψ : DirichletCharacter ℂ 3,∑ χ : DirichletCharacter ℂ 5,
      (B+J*log ((localConductor ψ*localConductor χ:ℕ):ℝ))^i := by
      apply sum_le_sum
      intro ψ hψ
      apply sum_le_sum
      intro χ hχ
      have hpos : 0<localConductor ψ*localConductor χ:=Nat.mul_pos (localConductor_pos ψ) (localConductor_pos χ)
      have hprod := Nat.le_of_dvd hpos (tensor_conductor_dvd_product ψ χ)
      have hp : 0<(tensor ψ χ).conductor := Nat.pos_of_dvd_of_pos (tensor ψ χ).conductor_dvd_level (by decide)
      have hlog := log_le_log (by exact_mod_cast hp : (0:ℝ)<(tensor ψ χ).conductor)
        (by exact_mod_cast hprod : ((tensor ψ χ).conductor:ℝ)≤((localConductor ψ*localConductor χ:ℕ):ℝ))
      exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _)))
        (add_le_add_right (mul_le_mul_of_nonneg_left hlog hJ) B) _
    _ = _ := by
      have he (ψ : DirichletCharacter ℂ 3) : (∑ χ : DirichletCharacter ℂ 5,(B+J*log ((localConductor ψ*localConductor χ:ℕ):ℝ))^i)=
        (if ψ=1 then B^i+3*(B+J*log 5)^i else (B+J*log 3)^i+3*(B+J*log 15)^i) := by
        by_cases h : ψ=1
        · rw [ite_eq_left h]
          have hh : (∑ χ : DirichletCharacter ℂ 5,(B+J*log ((localConductor ψ*localConductor χ:ℕ):ℝ))^i)=
              ∑ χ : DirichletCharacter ℂ 5,if χ=1 then B^i else (B+J*log 5)^i := by
            apply sum_congr rfl
            intro χ hχ
            by_cases hc : χ=1 <;> simp [localConductor,h,hc]
          rw [hh,sum_principal,show Nat.totient 5=4 by decide]; norm_num
        · rw [ite_eq_right h]
          have hh : (∑ χ : DirichletCharacter ℂ 5,(B+J*log ((localConductor ψ*localConductor χ:ℕ):ℝ))^i)=
              ∑ χ : DirichletCharacter ℂ 5,if χ=1 then (B+J*log 3)^i else (B+J*log 15)^i := by
            apply sum_congr rfl
            intro χ hχ
            by_cases hc : χ=1 <;> simp [localConductor,h,hc]
          rw [hh,sum_principal,show Nat.totient 5=4 by decide]; norm_num
      simp_rw [he]
      rw [sum_principal,show Nat.totient 3=2 by decide]
      norm_num
      ring

end
end Second.Frames
