import Second.Rows.Factors
import Second.Operators.PairTrace

/-! The geometric restrictions of the intervals and the added square
coordinates are imposed on actual prime factor spaces. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

def factorCost (θ M Y : ℝ) (q : ℕ) : ℝ :=
  if Real.log q ≤ M then cPlus θ else
  if Real.log q ≤ Y then cMinus θ else 0

def squareCoordinates (m : ℕ) (Z : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => Z < Real.log q ∧ q^2 ∣ m

def squareTrace (m : ℕ) (θ Z M Y : ℝ) : ℝ :=
  ∑ q ∈ squareCoordinates m Z, (1-factorCost θ M Y q)

theorem factorCost_bounds {θ M Y : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (q : ℕ) :
    0 ≤ factorCost θ M Y q ∧ factorCost θ M Y q ≤ 1 := by
  unfold factorCost cPlus cMinus
  split_ifs <;> constructor <;> linarith

theorem squareTrace_nonneg {m : ℕ} {θ Z M Y : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) : 0 ≤ squareTrace m θ Z M Y :=
  sum_nonneg fun q _ => sub_nonneg.mpr (factorCost_bounds ht hu q).2

theorem squareTrace_single {m q : ℕ} {θ Z M Y : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hq : q ∈ squareCoordinates m Z) :
    1-factorCost θ M Y q ≤ squareTrace m θ Z M Y :=
  single_le_sum (fun q _ => sub_nonneg.mpr (factorCost_bounds ht hu q).2) hq

theorem squareTrace_le {m : ℕ} {θ Z M Y : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hZM : Z ≤ M) (hMY : M ≤ Y) :
    squareTrace m θ Z M Y ≤ (ellC m Z M : ℝ) + ellB m M Y + ellH m Y := by
  have hm : squareTrace m θ Z M Y ≤ (squareCoordinates m Z).card := by
    unfold squareTrace
    calc
      _ ≤ ∑ q ∈ squareCoordinates m Z, (1:ℝ) :=
        sum_le_sum fun q _ => sub_le_self _ (factorCost_bounds ht hu q).1
      _ = _ := by simp
  have hsub : squareCoordinates m Z ⊆ m.primeFactors.filter fun q => ¬Real.log q ≤ Z := by
    intro q hq
    obtain ⟨hp,hz,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hp, not_le.mpr hz⟩
  have hcard := card_le_card hsub
  have hpart := card_filter_add_card_filter_not (s := m.primeFactors) (fun q => Real.log q ≤ Z)
  have hpart' := factor_partition m hZM hMY
  have hle : (squareCoordinates m Z).card ≤ ellC m Z M + ellB m M Y + ellH m Y := by
    unfold K low at hpart'
    omega
  exact hm.trans (by exact_mod_cast hle)

theorem upper_factor_dimension {m d : ℕ} {Z M Y b : ℝ}
    (hm : 2 ≤ m) (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hlog : Real.log m < b) (hsize : b ≤ (d+1)*Z) :
    ellC m Z M + ellB m M Y + ellH m Y ≤ d := by
  have h := bounded_factor_count hm hZ hZM hMY hlog
  by_contra! hbad
  have hc : (↑(d+1) : ℝ) ≤ (ellC m Z M : ℝ)+ellB m M Y+ellH m Y := by
    exact_mod_cast (show d+1 ≤ ellC m Z M + ellB m M Y + ellH m Y by omega)
  have h1 := mul_le_mul_of_nonneg_left hc hZ
  have h2 := mul_le_mul_of_nonneg_right hZM (Nat.cast_nonneg (ellB m M Y))
  have h3 := mul_le_mul_of_nonneg_right (hZM.trans hMY) (Nat.cast_nonneg (ellH m Y))
  push_cast at h1
  nlinarith only [h,hsize,h1,h2,h3]

/-- Four or more distinct prime factors cannot meet the low trace
conditions under the two product inequalities. -/
theorem at_most_three {m : ℕ} {Z M Y b : ℝ}
    (hm : 2 ≤ m) (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hlog : Real.log m < b) (hcut₁ : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y)
    (hC : ellC m Z M ≤ 1) (hCB : ellC m Z M = 0 ∨ ellB m M Y = 0)
    (hB : ellB m M Y ≤ 2) :
    ellC m Z M + ellB m M Y + ellH m Y ≤ 3 := by
  have h := bounded_factor_count hm hZ hZM hMY hlog
  by_contra! hbad
  have hy : 0 ≤ Y := hZ.trans (hZM.trans hMY)
  have hm' : 0 ≤ M := hZ.trans hZM
  by_cases hH : ellH m Y ≥ 4
  · have hreal : (4:ℝ) ≤ ellH m Y := by exact_mod_cast hH
    have hA := mul_le_mul_of_nonneg_left hreal hy
    have hB' := mul_nonneg hm' (Nat.cast_nonneg (ellB m M Y))
    have hC' := mul_nonneg hZ (Nat.cast_nonneg (ellC m Z M))
    linarith only [hcut₁,h,hA,hB',hC',hZM,hMY]
  by_cases hh : ellH m Y = 3
  · rw [hh] at h
    norm_num at h
    have hcb : (1:ℝ) ≤ (ellC m Z M : ℝ) + ellB m M Y := by
      exact_mod_cast (show 1 ≤ ellC m Z M + ellB m M Y by omega)
    have h1 := mul_le_mul_of_nonneg_left hcb hZ
    have h2 := mul_le_mul_of_nonneg_right hZM (Nat.cast_nonneg (ellB m M Y))
    nlinarith only [hcut₁,h,h1,h2]
  have hB' : ellB m M Y = 2 := by omega
  have hC' : ellC m Z M = 0 := by omega
  have hH' : ellH m Y = 2 := by omega
  rw [hB',hC',hH'] at h
  norm_num at h
  linarith

/-- Data of the paired spectrum on a completed row. The mass is the sum of
squares of the positive member in each alternating eigenvalue pair. -/
structure ModeRow (m : ℕ) (Z M Y θ : ℝ) where
  indices : Finset ℕ
  freqSq : ℕ → ℝ
  mass_nonneg : ∀ j ∈ indices, 0 ≤ freqSq j
  capC : deltaSq θ * pairMass indices freqSq ≤ 896/1000
  smallC : ellC m Z M ≤ 1 → pairMass indices freqSq = 0
  pairC : ellC m Z M = 2 → pairMass indices freqSq ≤ 1
  massB : ℝ
  massB_nonneg : 0 ≤ massB
  capB : epsilonSq θ * massB ≤ 55/10000
  massB_bound : massB ≤ 81
  smallB : ellB m M Y ≤ 1 → massB = 0
  pairB : ellB m M Y = 2 → massB = 0 ∨ massB = 1

namespace ModeRow
variable {m : ℕ} {θ Z M Y : ℝ} (r : ModeRow m Z M Y θ)

def DC : ℝ := pairMass r.indices r.freqSq
def DB : ℝ := r.massB
def EC : ℝ := Second.Operators.readC θ (ellC m Z M) r.indices r.freqSq
def EB : ℝ := Second.Operators.readB θ (ellB m M Y) r.massB
def ESq (_r : ModeRow m Z M Y θ) : ℝ := squareTrace m θ Z M Y
def total : ℝ := r.EC+r.EB+r.ESq

def value (h : ℝ) : ℝ := response h (K m Z) r.EC r.EB r.ESq

/-- The numerical reader is obtained from the two relative matrix
resolvents before any estimate or sign decision on the row. -/
theorem EC_eval (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    r.EC = traceC θ (ellC m Z M) r.indices r.freqSq :=
  Second.Operators.readC_eq _ ht hu r.mass_nonneg r.capC

theorem EB_eval (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    r.EB = traceB θ (ellB m M Y) r.massB :=
  Second.Operators.readB_eq _ ht hu r.massB_nonneg r.capB

theorem EC_small (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hC : ellC m Z M ≤ 1) : r.EC = cPlus θ * ellC m Z M :=
  (r.EC_eval ht hu).trans (traceC_zero_mass ht hu r.mass_nonneg (r.smallC hC) _)

theorem EC_large (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hC : 2 ≤ ellC m Z M) : 1 ≤ r.EC := by
  by_cases h2 : ellC m Z M = 2
  · rw [r.EC_eval ht hu, h2]
    exact traceC_small_dimension ht hu r.mass_nonneg (r.pairC h2)
  · have h3 : (3:ℝ) ≤ ellC m Z M := by exact_mod_cast (show 3 ≤ ellC m Z M by omega)
    have hc := (traceC_correction_bounds ht hu r.mass_nonneg r.capC).2.2
    have hp := mul_le_mul_of_nonneg_left h3 (parameter_bounds ht hu).1
    rw [r.EC_eval ht hu]
    unfold traceC cPlus at *
    linarith

theorem EC_nonneg (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) : 0 ≤ r.EC := by
  by_cases h : ellC m Z M ≤ 1
  · rw [r.EC_small ht hu h]
    have := (parameter_bounds ht hu).1
    positivity
  · exact zero_le_one.trans (r.EC_large ht hu (by omega))

theorem EB_lower (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    cMinus θ * ellB m M Y ≤ r.EB := by
  have h := (traceB_correction_bounds ht hu r.massB_nonneg r.capB).1
  rw [r.EB_eval ht hu]
  unfold traceB
  linarith

theorem EB_small (hB : ellB m M Y ≤ 1) : r.EB = cMinus θ*ellB m M Y := by
  rw [EB, r.smallB hB, Second.Operators.readB_zero]

theorem EB_two (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hB : ellB m M Y = 2) :
    r.EB = cMinus θ * 2 + θ*r.DB := by
  rw [r.EB_eval ht hu]
  rcases r.pairB hB with h | h
  · simp [DB,traceB,hB,h,traceB_zero_mass]
  · simp [DB,traceB,hB,h,traceB_one_mass ht hu]

theorem total_bounds (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hdim : ellC m Z M + ellB m M Y + ellH m Y ≤ 18) :
    0 ≤ r.total ∧ r.total ≤ 40 := by
  have ⟨hP,hM,_,_,hk⟩ := parameter_bounds ht hu
  have h1 := r.EC_nonneg ht hu
  have h2 := r.EB_lower ht hu
  have h3 := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  have h4 := squareTrace_le (m:=m) ht hu hZM hMY
  have h5 := (traceC_correction_bounds ht hu r.mass_nonneg r.capC).1
  have h6 := (traceB_correction_bounds ht hu r.massB_nonneg r.capB).2
  have hm : 0 ≤ r.DC := sum_nonneg r.mass_nonneg
  have hc := mul_nonneg hk hm
  have hcp : cPlus θ ≤ 1 := by unfold cPlus; linarith
  have hcm : cMinus θ ≤ 1 := by unfold cMinus; linarith
  have hEc' := mul_le_mul_of_nonneg_right hcp (Nat.cast_nonneg (ellC m Z M))
  have hEb' := mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg (ellB m M Y))
  have hdim' : (ellC m Z M:ℝ)+ellB m M Y+ellH m Y ≤ 18 := by exact_mod_cast hdim
  have hb' := mul_le_mul_of_nonneg_left r.massB_bound (show 0 ≤ (503/500:ℝ)*θ by positivity)
  have hb : 0 ≤ cMinus θ * (ellB m M Y:ℝ) := by positivity
  unfold DC at hm hc
  simp only [total, r.EC_eval ht hu, r.EB_eval ht hu, traceC, traceB, ESq] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,hc,hEc',hEb',hdim',hb',hu,hb]

theorem obstructionC (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hC : 2 ≤ ellC m Z M) :
    1 ≤ r.total := by
  have hc := r.EC_large ht hu hC
  have hb := r.EB_lower ht hu
  have hm := (parameter_bounds ht hu).2.1
  have hB : 0 ≤ cMinus θ * (ellB m M Y:ℝ) := by positivity
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  unfold total ESq
  linarith only [hc,hb,hB,hs]

theorem obstructionCB (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hC : 1 ≤ ellC m Z M) (hB : 1 ≤ ellB m M Y) : 1 ≤ r.total := by
  by_cases h2 : 2 ≤ ellC m Z M
  · exact r.obstructionC ht hu h2
  have hC' : ellC m Z M = 1 := by omega
  have hc := r.EC_small ht hu (by omega)
  rw [hC',Nat.cast_one,mul_one] at hc
  have hb := r.EB_lower ht hu
  have hm := (parameter_bounds ht hu).2.1
  have hB' : (1:ℝ) ≤ ellB m M Y := by exact_mod_cast hB
  have hb' := mul_le_mul_of_nonneg_left hB' hm
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  unfold total ESq cPlus cMinus at *
  linarith only [hc,hb,hb',hs]

theorem obstructionB (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hB : 3 ≤ ellB m M Y) :
    1 ≤ r.total := by
  have hc := r.EC_nonneg ht hu
  have hb := r.EB_lower ht hu
  have hm := (parameter_bounds ht hu).2.1
  have hB' : (3:ℝ) ≤ ellB m M Y := by exact_mod_cast hB
  have hb' := mul_le_mul_of_nonneg_left hB' hm
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  unfold total ESq cMinus at *
  linarith only [hc,hb,hb',hs,hu]

theorem obstructionSq (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hZM : Z ≤ M) (hMY : M ≤ Y) (hK : K m Z = 0) (hm : 2 ≤ m)
    (hnot : ¬ Squarefree m) : 1 ≤ r.total := by
  by_cases hC : 2 ≤ ellC m Z M
  · exact r.obstructionC ht hu hC
  rw [Nat.squarefree_iff_prime_squarefree] at hnot
  push Not at hnot
  obtain ⟨q,hq,hd⟩ := hnot
  have hqp := hq.mem_primeFactors (dvd_trans (dvd_mul_right q q) hd) (by omega : m ≠ 0)
  have hZq : Z < Real.log q := by
    by_contra! hn
    have hL : q ∈ low m Z := mem_filter.mpr ⟨hqp,hn⟩
    have hc := card_pos.mpr ⟨q,hL⟩
    unfold K at hK
    omega
  have hqs : q ∈ squareCoordinates m Z :=
    mem_filter.mpr ⟨hqp,hZq,(by simpa [pow_two] using hd)⟩
  have hs := squareTrace_single (M:=M) (Y:=Y) ht hu hqs
  have hc := r.EC_nonneg ht hu
  have hb := r.EB_lower ht hu
  have hm' := (parameter_bounds ht hu).2.1
  have hB0 : 0 ≤ cMinus θ*(ellB m M Y:ℝ) := by positivity
  unfold factorCost at hs
  split_ifs at hs with hM hY
  · have hqC : q ∈ bandC m Z M := mem_filter.mpr ⟨hqp,hZq,hM⟩
    have h1 := card_pos.mpr ⟨q,hqC⟩
    have h2 : ellC m Z M = 1 := by unfold ellC at *; omega
    have he := r.EC_small ht hu (by omega)
    rw [h2,Nat.cast_one,mul_one] at he
    unfold total ESq
    linarith only [hb,hB0,hs,he]
  · have hqB : q ∈ bandB m M Y := mem_filter.mpr ⟨hqp,not_le.mp hM,hY⟩
    have h1 : 1 ≤ ellB m M Y := card_pos.mpr ⟨q,hqB⟩
    have h1' : (1:ℝ) ≤ ellB m M Y := by exact_mod_cast h1
    have he := mul_le_mul_of_nonneg_left h1' hm'
    unfold total ESq
    linarith only [hb,he,hs,hc]
  · unfold total ESq
    linarith only [hb,hB0,hs,hc]

end ModeRow
end Second.Rows

