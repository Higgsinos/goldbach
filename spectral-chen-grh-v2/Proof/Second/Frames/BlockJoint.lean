import Second.Frames.BlockTransport

/-! The absolute joint moments of one mask block reindex exactly at its
physical modulus. All frequencies other than the joint principal one
are retained in the sum. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)

variable (c : Cell) {s d e : Finset ℕ} {N U : ℕ}

theorem jointMoment_block {t : Finset s} (hs : ∀ p∈s,p.Prime)
    (hd : d∈labels (level s) N U) (he : e∈labels (level s) N U)
    (hunit : ∀ i∈c.sample N,(prod i).Coprime (level s))
    (ψ : BlockFamily t) (χ : Family d e) :
    jointMoment c N s d e (extendBlock t ψ) χ = complexMass c N (fun n=>
      tensor (toCharacter (blockPrimes t) (blockToLocal t ψ)) (toCharacter (d∪e) χ) n) := by
  unfold jointMoment complexMass tensorEval
  apply sum_congr rfl
  intro i hi
  change _=(c.density N i:ℂ)*tensor (toCharacter (blockPrimes t) (blockToLocal t ψ)) (toCharacter (d∪e) χ) (prod i)
  rw [tensor_eval,toCharacter_eval (fun p hp=>hs p (blockPrimes_subset t hp)),
    toCharacter_eval (union_primes hd he),block_eval t ψ (hunit i hi)]
  unfold localEval
  ring

theorem block_level_dvd (t : Finset s) : level (blockPrimes t)∣level s := by
  exact prod_dvd_prod_of_subset _ _ (fun p=>p) (blockPrimes_subset t)

theorem block_level_coprime {t : Finset s} (hd : d∈labels (level s) N U) (he : e∈labels (level s) N U) :
    (level (blockPrimes t)).Coprime (level (d∪e)) :=
  (union_level_coprime hd he).of_dvd_left (block_level_dvd t)

theorem complete_joint_block {t : Finset s} (hs : ∀ p∈s,p.Prime)
    (hd : d∈labels (level s) N U) (he : e∈labels (level s) N U)
    (hunit : ∀ i∈c.sample N,(prod i).Coprime (level s)) :
    (∑ ψ : BlockFamily t,∑ χ∈univ.filter (fun χ : Family d e=>
      extendBlock t ψ≠(fun _=>1)∨χ≠tensorPrincipal d e),‖jointMoment c N s d e (extendBlock t ψ) χ‖)=
    ∑ χ∈(univ : Finset (DirichletCharacter ℂ (level (blockPrimes t)*level (d∪e)))).erase 1,
      ‖complexMass c N (fun n=>χ n)‖ := by
  let k:=level (blockPrimes t)
  let l:=level (d∪e)
  have hks : ∀ p∈blockPrimes t,p.Prime := fun p hp=>hs p (blockPrimes_subset t hp)
  have hls:=union_primes hd he
  letI : NeZero k:=⟨(level_pos hks).ne'⟩
  letI : NeZero l:=⟨(level_pos hls).ne'⟩
  letI : NeZero (k*l):=⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let Ak := (blockToLocal t).trans (completeCharacters hks)
  let Al := completeCharacters hls
  let F (χ : DirichletCharacter ℂ (k*l)) : ℝ := if χ≠1 then ‖complexMass c N (fun n=>χ n)‖ else 0
  have hkl : k.Coprime l := block_level_coprime hd he
  calc
    _ = ∑ ψ : BlockFamily t,∑ χ : Family d e,F (tensor (Ak ψ) (Al χ)) := by
      apply sum_congr rfl
      intro ψ hψ
      rw [sum_filter]
      apply sum_congr rfl
      intro χ hχ
      have hA : Ak ψ=1 ↔ extendBlock t ψ=(fun _=>1) := by
        change toCharacter (blockPrimes t) (blockToLocal t ψ)=1 ↔ _
        rw [toCharacter_eq_one hks,extendBlock_one_iff,←blockToLocal_principal]
        exact (blockToLocal t).injective.eq_iff
      have hB : Al χ=1 ↔ χ=tensorPrincipal d e := toCharacter_eq_one hls χ
      have hC : tensor (Ak ψ) (Al χ)≠1 ↔ extendBlock t ψ≠(fun _=>1)∨χ≠tensorPrincipal d e := by
        rw [ne_eq,tensor_eq_one_iff hkl,hA,hB,not_and_or]
      unfold F
      by_cases h : extendBlock t ψ≠(fun _=>1)∨χ≠tensorPrincipal d e
      · rw [ite_eq_left h,ite_eq_left (hC.mpr h),jointMoment_block c hs hd he hunit]
        rfl
      · rw [ite_eq_right h,ite_eq_right (mt hC.mp h)]
    _ = ∑ ψ : DirichletCharacter ℂ k,∑ χ : DirichletCharacter ℂ l,F (tensor ψ χ) := by
      calc
        _ = ∑ ψ : BlockFamily t,∑ χ : DirichletCharacter ℂ l,F (tensor (Ak ψ) χ) := by
          apply sum_congr rfl
          intro ψ hψ
          exact Equiv.sum_comp Al (fun χ=>F (tensor (Ak ψ) χ))
        _ = _ := Equiv.sum_comp Ak (fun ψ=>∑ χ : DirichletCharacter ℂ l,F (tensor ψ χ))
    _ = ∑ χ,F χ := complete_pair_sum hkl F
    _ = _ := by
      rw [←sum_filter]
      have hh : univ.filter (fun χ : DirichletCharacter ℂ (k*l)=>χ≠1)=univ.erase 1 := by ext χ; simp
      rw [hh]

end
end Second.Frames
