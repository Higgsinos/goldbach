import Second.Frames.HalfHS
import Second.Frames.HalfTrace
import Second.Rows.ReflectionG

/-! The reflected prime mass estimates on the half-line, transferred
back to the genuine F₃ and G₃ arithmetic row counts. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SignedReflection.Targets

theorem halfZ_large (N : ℕ) (hL : 4600≤log N) : 12000≤halfZ N := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith [exp_one_gt_d9] : (2:ℝ)≤exp 1) 20
  rw [← exp_nat_mul] at h
  norm_num at h
  exact (by norm_num : (12000:ℝ)≤1048576).trans (h.trans (exp_le_exp.mpr (by linarith : (20:ℝ)≤0.089*log N)))

theorem half_large_price (g : GRH) (b : Bool) (N : ℕ) (hN : 0<N)
    (hL : 4600≤log N) (heven : 2∣N) :
    (halfFrame b N hL).largeMass N (halfU (log N)) /
      (((N:ℝ)/6)*V N (halfZ N)) ≤ if b then 0.163 else 0.187 := by
  let L := log N
  let U := halfU L
  let z := halfZ N
  let f := halfFrame b N hL
  let α := baseAlpha halfBase N
  let G := columnMass (labels 15 N U) colH
  let M : ℝ := if b then 0.245 else 0.2814
  let D := M+1/10^14
  let ε := 3/(z-1)
  have hα := halfAlpha_pos N
  have hD : 0<D := by cases b <;> norm_num [D,M]
  have hU : 15≤U := halfU_ge L hL
  have hG : 0<G := columnMass_pos 15 N (by omega)
  have hz := halfZ_large N hL
  have hε : ε≤0.001 := (div_le_iff₀ (by linarith : 0<z-1)).mpr (by linarith)
  have hη : 0.999≤1-ε := by linarith
  have hη' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.999) hη 2
  have hV : 0<V N z := V_pos N z
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hX : 0<(N:ℝ)/6 := by positivity
  have hM : (∑ i∈f.sample, f.density N i) / ((N:ℝ)/6) ≤ M := by
    apply (div_le_iff₀ hX).mpr
    cases b
    · simpa [f,M,halfFrame,mul_comm] using halfF_mass g N hL
    · simpa [f,M,halfFrame,mul_comm] using halfG_mass g N hL hN
  have hgram := frame_gram_uniform g b N hN hL M hM
  have hhgram : ∀ v : Finset ℕ → ℝ, energy f.sample (f.maskedWeight N 15 α)
      (synth (labels 15 N U) (fun d i => column N d (prod i)) v) ≤
      D*(∑ d∈labels 15 N U,(v d)^2) := hgram
  have hgt := frame_factors_gt b N hL
  have hrow := f.loss_three_columns (N := N) (K := 15) (U := U) (frame_primes b N hL)
    (show 2≤z by linarith) hgt.1 hgt.2.1 hgt.2.2
  have hmass := f.largeMass_uniform hN (by decide : 0<15) hU (frame_nonnegative b N hL)
    hα hD (show ε<1 by linarith) hrow hhgram
  have hdiv := div_le_div_of_nonneg_right hmass (mul_pos hX hV).le
  have hratio := half_trace_ratio g N hN heven hL
  have hcalc : α*((N:ℝ)/6)*(D/(G*(1-ε)^2))/(((N:ℝ)/6)*V N z) =
      (α/(V N z*G))*(D/(1-ε)^2) := by
    field_simp [hN'.ne',hV.ne',hG.ne',show 1-ε≠0 by linarith]
  change f.largeMass N U / (((N:ℝ)/6)*V N z) ≤ _
  refine hdiv.trans ?_
  rw [hcalc]
  have hpositive : 0<(1-ε)^2 := sq_pos_of_pos (by linarith)
  have hp := div_le_div_of_nonneg_left hD.le (by norm_num : (0:ℝ)<(0.999)^2) hη'
  refine (mul_le_mul hratio hp (div_nonneg hD.le hpositive.le) (by norm_num)).trans ?_
  cases b <;> norm_num [M,D]

theorem half_endpoint (N : ℕ) (hN : 0<N) (hL : 4600≤log N) :
    log N*(halfU (log N):ℝ)/(((N:ℝ)/6)*V N (halfZ N)) ≤ 0.001 := by
  let L := log N
  let U := halfU L
  let z := halfZ N
  have hL' : 0<L := by dsimp [L]; linarith
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hz := halfZ_large N hL
  have hV := V_pos N z
  have hweak := weak_survival N (show 2≤z by linarith)
  have hB : 0<((N:ℝ)/6)*V N z := by positivity
  have hz' : 0<z := by linarith
  have hVinv : 1/V N z≤z := (div_le_iff₀ hV).mpr hweak
  have hU := halfU_le_exp L
  change L*(U:ℝ)/(((N:ℝ)/6)*V N z) ≤ _
  have he : L*(U:ℝ)/(((N:ℝ)/6)*V N z) = 6*L*(U:ℝ)*(1/V N z)/N := by ring
  rw [he]
  have hh : 6*L*(U:ℝ)*(1/V N z)/N ≤ 6*L*exp (0.2425*L)*z/N := by
    gcongr <;> positivity
  refine hh.trans ?_
  have hNexp : (N:ℝ)=exp L := (Real.exp_log hN').symm
  have he' : 6*L*exp (0.2425*L)*z/N = 6*L*exp (-0.6685*L) := by
    unfold z halfZ
    change 6*L*exp (0.2425*L)*exp (0.089*L)/↑N = _
    rw [mul_assoc (6*L),← exp_add,hNexp,mul_div_assoc,← exp_sub]
    congr 1
    congr 1
    ring
  rw [he']
  have h1 : L≤10*exp (0.1*L) := by linarith [add_one_le_exp (0.1*L)]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤6))
    (exp_pos (-0.6685*L)).le
  calc
    _ ≤ 6*(10*exp (0.1*L))*exp (-0.6685*L) := h2
    _ = 60*exp (-0.5685*L) := by rw [show 6*(10*exp (0.1*L))*exp (-0.6685*L) =
      60*(exp (0.1*L)*exp (-0.6685*L)) by ring,← exp_add]; congr 1; congr 1; ring
    _ ≤ 60*exp (-20) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by dsimp [L]; linarith)) (by norm_num)
    _ ≤ _ := by
      rw [exp_neg, ← one_div, mul_one_div]
      have hh : (2:ℝ)^20 ≤ exp 20 := by
        calc
          _ ≤ (exp 1)^20 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 20
          _ = _ := by rw [← exp_nat_mul]; norm_num
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh).trans (by norm_num)

theorem halfF_L_eq (N : ℕ) (hL : 4600≤log N) (U : ℕ) :
    (infinite (log N) hL).L N (reflectedPrime N U) = (halfF N hL).largeMass N U := by
  unfold AsymFrame.largeMass AsymFrame.selected halfF
  rw [AsymFrame.shortLong_sample,sum_filter]
  unfold L reflectedPrime
  apply sum_congr rfl
  intro i hi
  rw [AsymFrame.shortLong_density]
  split_ifs <;> ring

theorem halfF_row_bound (g : GRH) {N : ℕ} (hN : 0<N) (hL : 4600≤log N)
    (heven : 2∣N) (c : Second.Rows.Cell N)
    (hZ : c.Z=0.089*log N) (hY : c.Y=log N/3) (hb : c.b=log N)
    (hB : c.Bstar=((N:ℝ)/6)*V N (halfZ N)) : c.F₃ ≤ 0.190 := by
  have h := Second.Rows.Reflection.F₃_frame c (infinite (log N) hL)
    (by simp [infinite,hZ]) (by simp [infinite,hY]) (by simp [infinite,hb]) (halfU (log N))
  rw [halfF_L_eq,hb,hB,add_div] at h
  have hp := half_large_price g false N hN hL heven
  change (halfF N hL).largeMass N (halfU (log N))/(((N:ℝ)/6)*V N (halfZ N)) ≤ 0.187 at hp
  linarith only [h,hp,half_endpoint N hN hL]

theorem halfG_row_bound (g : GRH) {N : ℕ} (hN : 0<N) (hL : 4600≤log N)
    (heven : 2∣N) (c : Second.Rows.Cell N)
    (hZ : c.Z=0.089*log N) (hM : c.M=log N/6) (hY : c.Y=log N/3) (hb : c.b=log N)
    (hB : c.Bstar=((N:ℝ)/6)*V N (halfZ N)) : c.G₃ ≤ 0.25 := by
  have hshort : ∀ q∈Second.Rows.activeBand N c.M c.Y, q∈(halfG N hL).short := by
    intro q hq
    obtain ⟨hactive,hY'⟩ := mem_filter.mp hq
    obtain ⟨hr,hp,hcop,hM'⟩ := mem_filter.mp hactive
    have hp' : 0<(q:ℝ) := by exact_mod_cast hp.pos
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((log_le_iff_le_exp hp').mp (hY ▸ hY')))),
      hp,(lt_log_iff_exp_lt hp').mp (hM ▸ hM'),?_⟩
    exact hcop
  have hmed : ∀ q : ℕ, q.Prime → c.M < log q → log q ≤ c.Y →
      q ∈ (halfG N hL).long₁ ∧ (halfG N hL).g₁ q = 1 := by
    intro q hp h1 h2
    exact (middleCell (log N) hL).long_plateau hp (by simpa [middleCell,hM] using h1.le)
      (by unfold U middleCell; rw [hY] at h2; linarith)
  have hhigh : ∀ q : ℕ, q.Prime → c.Y < log q → log q ≤ 2*c.Y →
      q ∈ (halfG N hL).long₂ ∧ (halfG N hL).g₂ q = 1 := by
    intro q hp h1 h2
    exact (highCell (log N) hL).long_plateau hp (by simpa [highCell,hY] using h1.le)
      (by unfold U highCell; rw [hY] at h2; linarith)
  have h := Second.Rows.Reflection.G₃_frame c (halfG N hL) (by simpa [halfG,infinite] using hb.symm)
    rfl (halfG_nonnegative N hL) hshort hmed hhigh (halfU (log N))
  change c.G₃ ≤ (c.b*(halfU (log N):ℝ)+(halfG N hL).largeMass N (halfU (log N)))/c.Bstar at h
  rw [hb,hB,add_div] at h
  have hp := half_large_price g true N hN hL heven
  change (halfG N hL).largeMass N (halfU (log N))/(((N:ℝ)/6)*V N (halfZ N)) ≤ 0.163 at hp
  linarith only [h,hp,half_endpoint N hN hL]

end
end Second.Frames

