import Second.Frames.Harmonic30
import Second.Frames.TraceLower

/-! The compact-range column trace, including the constant term and the
square-root endpoint moment. All terms outside the column cutoff have the
correct sign before the unrestricted Euler product is formed. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem base30_subset_factors {K N : ℕ} (hKN : 0<K*N) (h2 : 2∣K*N) (h3 : 3∣K) (h5 : 5∣K) :
    base30⊆(K*N).primeFactors := by
  intro p hp
  have hh : p=2∨p=3∨p=5 := by simpa [base30] using hp
  rcases hh with rfl|rfl|rfl
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hKN.ne'⟩
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd_mul_of_dvd_left h3 N,hKN.ne'⟩
  · exact Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_of_dvd_left h5 N,hKN.ne'⟩

theorem traceEuler_one {P : Finset ℕ} (hP : ∀ p∈P,3≤p) : 1≤traceEuler P := by
  unfold traceEuler
  exact one_le_prod₀ fun p hp=>by linarith [traceLocal_nonneg (hP p hp)]

def traceRootWeight (d : Finset ℕ) : ℝ := traceWeight d*√(level d)

theorem column_trace_compact {K N U : ℕ} (hKN : 0<K*N) (h2 : 2∣K*N)
    (h3 : 3∣K) (h5 : 5∣K) (hU : 16000000≤U)
    (hlog : (∑ p∈eligible K N U,lossTerm p)≤0.17)
    (hroot : (∑ r∈(eligible K N U).powerset,traceRootWeight r)≤2) :
    densityProduct (K*N).primeFactors*traceEuler (eligible K N U)*(log U+2.03)≤
      columnMass (labels K N U) colH := by
  let P:=eligible K N U
  let J:=labels K N U
  let D:=(K*N).primeFactors
  let ρ:=densityProduct D
  have hP (p : ℕ) (hp : p∈P) : 3≤p := (mem_filter.mp hp).2.2.1
  have hρ : 0≤ρ := densityProduct_nonneg (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
  have hE := traceEuler_one hP
  have hU' : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have hsqrtU:=sqrt_pos.2 hU'
  let A (r : Finset ℕ):=traceWeight r*(log U-log (level r)+2.22)-32/√(U:ℝ)*traceRootWeight r
  have hsingle (r : Finset ℕ) (hr : r∈J) :
      ρ*A r≤(labelWeight r/(level r:ℝ))*coprimeH D (U/level r) := by
    have hlev : 0<level r := label_level_pos hr
    have hlev' : (0:ℝ)<level r := by exact_mod_cast hlev
    have hx : 0<(U:ℝ)/level r := div_pos hU' hlev'
    have hh:=H30_lower hx
    rw [floor_div_nat (U:ℝ) hU'.le hlev,Nat.floor_natCast] at hh
    have hh':=coprimeH_extend (base30_subset_factors hKN h2 h3 h5)
      (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le) (U/level r) _ hh
    have htw:=traceWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) hP
    rw [log_div hU'.ne' hlev'.ne',Real.sqrt_div hU'.le] at hh'
    have he : 32/(√(U:ℝ)/√(level r:ℝ))=32/√(U:ℝ)*√(level r:ℝ) := by
      rw [div_div_eq_mul_div]
      ring
    rw [he] at hh'
    rw [traceWeight_eq hr]
    refine (mul_le_mul_of_nonneg_left hh' htw).trans_eq' ?_
    unfold A traceRootWeight
    ring
  have hmain:=(sum_le_sum hsingle).trans (column_convolution hKN h2)
  rw [←mul_sum] at hmain
  have htail : (∑ r∈P.powerset,A r)≤∑ r∈J,A r := by
    have hsub : J⊆P.powerset := filter_subset _ _
    refine sum_le_sum_of_subset_of_nonpos hsub fun r hr hnot=>?_
    have hlarge : U<level r := Nat.lt_of_not_ge (fun h=>hnot (mem_filter.mpr ⟨hr,h⟩))
    have hlarge' : (U:ℝ)≤level r := by exact_mod_cast hlarge.le
    have hL:=log_le_log hU' hlarge'
    have hsq:=sqrt_le_sqrt hlarge'
    have htw:=traceWeight_nonneg (mem_powerset.mp hr) hP
    have hfee : (32:ℝ)≤32/√(U:ℝ)*√(level r:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hsqrtU]
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    unfold A traceRootWeight
    have h := mul_le_mul_of_nonneg_left (show log U-log (level r)+2.22≤32/√(U:ℝ)*√(level r:ℝ) by linarith) htw
    nlinarith only [h]
  have hbelow:=(mul_le_mul_of_nonneg_left htail hρ).trans hmain
  have hsum : (∑ r∈P.powerset,A r)=traceEuler P*(log U+2.22-∑ p∈P,lossTerm p)-32/√(U:ℝ)*∑ r∈P.powerset,traceRootWeight r := by
    unfold A
    simp only [sum_sub_distrib,mul_add,mul_sub,sum_add_distrib,←sum_mul,←mul_sum,
      traceWeight_total,traceEuler_logmoment hP,lossTerm]
    ring
  rw [hsum] at hbelow
  have hmin : (4000:ℝ)≤√(U:ℝ) := (Real.le_sqrt (by norm_num) hU'.le).mpr (by exact_mod_cast hU)
  have hfee : (32:ℝ)/√(U:ℝ)*2≤0.02 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hsqrtU]
    linarith
  have hfee' : 32/√(U:ℝ)*(∑ r∈P.powerset,traceRootWeight r)≤0.02*traceEuler P := by
    refine (mul_le_mul_of_nonneg_left hroot (by positivity)).trans (hfee.trans ?_)
    linarith
  have hh: traceEuler P*(log U+2.03)≤traceEuler P*(log U+2.22-∑ p∈P,lossTerm p)-
      32/√(U:ℝ)*∑ r∈P.powerset,traceRootWeight r := by
    have h := mul_le_mul_of_nonneg_left (show log U+2.05≤log U+2.22-∑ p∈P,lossTerm p by linarith) (by linarith [hE] : 0≤traceEuler P)
    linarith only [h,hfee']
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh hρ).trans hbelow

end
end Second.Frames

