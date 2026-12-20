import Second.Flow.CompactSource
import Second.Flow.PriceValidity

namespace Second.Flow.Compact

open Real Finset
open SpectralChen.Resolvent.Finite (inverse_bound)
open scoped Classical
noncomputable section

def slotMass (M : ℕ) : ℝ := ((M:ℝ)/S)/ordinaryU

lemma slotMass_nonneg (M : ℕ) : 0 ≤ slotMass M := by unfold slotMass ordinaryU; positivity

lemma rounded_shift {j0 k0 k : ℕ} (hk0 : 0 < k0) (hk : 0 < k) :
    (j0:ℝ)/k0 ≤ (ceilNat (j0*k) k0:ℝ)/k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast le_ceilNat_mul (j0*k) k0 hk0

lemma coarse_slot_round {j0 k0 j k : ℕ} (hk0 : 0 < k0) (hk : 0 < k)
    (hj : j0*k ≤ j*k0) :
    ordinaryU*exp ((j0:ℝ)/k0-(j:ℝ)/k) ≤
      (ceilNat (4989*S*T) (5000*expLower (j*k0-j0*k) (k*k0)) : ℝ)/S := by
  let B := ceilNat (4989*S*T) (5000*expLower (j*k0-j0*k) (k*k0))
  have hlower : 0 < 5000*expLower (j*k0-j0*k) (k*k0) := Nat.mul_pos (by decide) (expLower_pos _ _)
  have h := le_ceilNat_mul (4989*S*T) _ hlower
  have h' : (4989*S)*T ≤ (5000*B)*expLower (j*k0-j0*k) (k*k0) := by
    simpa [B,mul_left_comm,mul_assoc,mul_comm] using h
  have hb := inverse_bound (Nat.mul_pos hk hk0) h'
  push_cast [Nat.cast_sub hj] at hb
  have he : -(((j:ℝ)*k0-j0*k)/((k:ℝ)*k0)) = (j0:ℝ)/k0-(j:ℝ)/k := by field_simp; ring
  rw [he] at hb
  rw [le_div_iff₀ priceScale_real_pos]
  unfold ordinaryU
  linarith only [hb]

lemma exact_slot_round {j k M W : ℕ} (hk : 0 < k) (hM : 0 < M) :
    exp (-((j:ℝ)/k))*((W:ℝ)/(5000*M*10^14)) ≤
      (ceilNat (S*T*W) (5000*M*10^14*expLower j k):ℝ)/S := by
  let B := ceilNat (S*T*W) (5000*M*10^14*expLower j k)
  have hlower : 0 < 5000*M*10^14*expLower j k := by positivity [expLower_pos j k]
  have h := le_ceilNat_mul (S*T*W) _ hlower
  have h' : (S*W)*T ≤ (5000*M*10^14*B)*expLower j k := by
    simpa [B,mul_left_comm,mul_assoc,mul_comm] using h
  have hb := inverse_bound hk h'
  push_cast at hb
  rw [le_div_iff₀ priceScale_real_pos,show exp (-((j:ℝ)/k))*((W:ℝ)/(5000*M*10^14))*S =
    ((S:ℝ)*W*exp (-((j:ℝ)/k)))/(5000*M*10^14) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  change _ ≤ (B:ℝ)*(5000*M*10^14)
  nlinarith only [hb]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma slot_mass_bound (r : ι → ℝ) (w : ι → ℝ) {M : ℕ}
    (hmass : (∑ p, w p*(r p)⁻¹) ≤ (M:ℝ)/S) :
    (∑ p, influence r ordinaryU w p) ≤ slotMass M := by
  unfold influence ordinaryU slotMass
  simp_rw [div_eq_mul_inv,←mul_assoc]
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right hmass (by norm_num)

lemma slot_weighted_bound (r : ι → ℝ) (hr : ∀ p, 0 < r p) (w : ι → ℝ)
    {j0 k0 k M : ℕ} (terminal : Bool) (hk0 : 0 < k0) (hk : 0 < k) (hM : 0 < M)
    (hw : ∀ p, 0 ≤ w p)
    (hshift : ∀ p, 0 < w p → log (r p+2) ≤ (j0:ℝ)/k0)
    (hmass : (∑ p, w p*(r p)⁻¹) ≤ (M:ℝ)/S)
    (hweighted : j0≤13*k0 → terminal=false →
      (∑ p, w p*(r p)⁻¹*(r p+1)) ≤
        (∑ l ∈ Ioc (max 153 ((j0-1)*(32/k0))) (j0*(32/k0)), Atoms.table l:ℕ)/(10^14:ℝ)) :
    (∑ p, influence r ordinaryU w p*attenuation r p ordinaryU ((ceilNat (j0*k) k0:ℝ)/k)) ≤
      slotMass M*((slotAttenuation j0 k0 (ceilNat (j0*k) k0) k M terminal:ℝ)/S) := by
  let j := ceilNat (j0*k) k0
  let V := ∑ p, influence r ordinaryU w p*attenuation r p ordinaryU ((j:ℝ)/k)
  let coarse := ceilNat (4989*S*T) (5000*expLower (j*k0-j0*k) (k*k0))
  let fine := ∑ l ∈ Ioc (max 153 ((j0-1)*(32/k0))) (j0*(32/k0)), Atoms.table l
  let W := 4989*S*fine + (5000-4989)*M*10^14
  let exactB := ceilNat (S*T*W) (5000*M*10^14*expLower j k)
  have hu : 0 < ordinaryU := by norm_num [ordinaryU]
  have hu' : ordinaryU<1 := by norm_num [ordinaryU]
  have hd := rounded_shift (j0:=j0) hk0 hk
  have hcoarse := weighted_slot_coarse r hr w hu (by norm_num [ordinaryU]) hd hw hshift hmass
  have hstep : j0*k ≤ j*k0 := le_ceilNat_mul (j0*k) k0 hk0
  have hc : V ≤ slotMass M*((coarse:ℝ)/S) := by
    apply hcoarse.trans
    exact mul_le_mul_of_nonneg_left (coarse_slot_round hk0 hk hstep) (slotMass_nonneg M)
  have hone : V ≤ slotMass M*(1:ℝ) := by
    rw [mul_one]
    apply le_trans _ (slot_mass_bound _ _ hmass)
    apply sum_le_sum
    intro p hp
    by_cases h : w p=0
    · simp [h,influence]
    · have hpos : 0 < w p := (hw p).lt_of_ne (Ne.symm h)
      have ha := attenuation_lt_one r p (hr p) hu' ((hshift p hpos).trans hd)
      exact mul_le_of_le_one_right (influence_nonneg r p (hr p) hu w (hw p)) ha.le
  have hexact : j0≤13*k0 → terminal=false → V ≤ slotMass M*((exactB:ℝ)/S) := by
    intro h1 h2
    have h := weighted_slot_exact r hr w (d:=((j:ℝ)/k)) hu hu'.le hw hmass (hweighted h1 h2)
    have hb := exact_slot_round (j:=j) (W:=W) hk hM
    have hE : exp (-((j:ℝ)/k))*((fine:ℝ)/10^14+(1/ordinaryU-1)*((M:ℝ)/S)) =
        slotMass M*(exp (-((j:ℝ)/k))*((W:ℝ)/(5000*M*10^14))) := by
      unfold slotMass W ordinaryU
      push_cast
      have hS := priceScale_real_pos.ne'
      have hM' : (M:ℝ) ≠ 0 := by positivity
      norm_num only [Nat.reduceSub]
      field_simp [hS,hM']
    exact h.trans (hE.le.trans (mul_le_mul_of_nonneg_left hb (slotMass_nonneg M)))
  change V ≤ slotMass M*((((min S (if j0≤13*k0 ∧ !terminal then min coarse exactB else coarse)):ℕ):ℝ)/S)
  rw [Nat.cast_min,←min_div_div_right priceScale_real_pos.le,
    div_self priceScale_real_pos.ne',mul_min_of_nonneg _ _ (slotMass_nonneg M)]
  apply le_min hone
  by_cases h : j0≤13*k0 ∧ !terminal
  · have ht : terminal=false := by cases terminal <;> simp_all
    rw [if_pos h,Nat.cast_min,←min_div_div_right priceScale_real_pos.le,mul_min_of_nonneg _ _ (slotMass_nonneg M)]
    exact le_min hc (hexact h.1 ht)
  · have h' : ¬(j0≤13*k0 ∧ terminal=false) := by simpa using h
    simpa [h,h'] using hc

/-- A real weighted slot is enclosed by the stored integer block step. -/
theorem slotStep_valid (P : PriceTable) (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p)
    (symbol : Bool) (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (H : ℕ) (a w : ι → ℝ) (k0 k j0 M : ℕ) (terminal : Bool)
    (hk0 : 0 < k0) (hk : 0 < k) (hj0 : 0 < j0)
    (ha : ∀ p, 0 ≤ a p) (hw : ∀ p, 0 ≤ w p) (ha1 : ∀ p, a p+w p ≤ 1)
    (hshift : ∀ p, 0 < w p → log (r p+2) ≤ (j0:ℝ)/k0)
    (hmass : (∑ p, w p*(r p)⁻¹) ≤ (M:ℝ)/S)
    (hweighted : j0≤13*k0 → terminal=false →
      (∑ p, w p*(r p)⁻¹*(r p+1)) ≤
        (∑ l ∈ Ioc (max 153 ((j0-1)*(32/k0))) (j0*(32/k0)), Atoms.table l:ℕ)/(10^14:ℝ))
    (halpha : 2*S*coarseMass M+(alphaPrice M)^2 ≤ 2*S*alphaPrice M)
    (hold : P.Valid r H (50/193) (601/1000) 10000000 (compactC r symbol) a k) :
    (slotStep k0 k P j0 M terminal).Valid r H (50/193) (601/1000) 10000000 (compactC r symbol)
      (fun p => a p+w p) k := by
  have hr' : ∀ p, 0 < r p := fun p => zero_lt_one.trans_le (hr p)
  by_cases hzero : M=0
  · have hW : ∀ p, w p=0 := by
      intro p
      have hterm := Finset.single_le_sum (s:=univ) (f:=fun p => w p*(r p)⁻¹)
        (fun p _ => mul_nonneg (hw p) (inv_nonneg.mpr (hr' p).le)) (mem_univ p)
      rw [hzero] at hmass
      simp at hmass
      have hh : w p*(r p)⁻¹ ≤ 0 := hterm.trans hmass
      exact le_antisymm (nonpos_of_mul_nonpos_left hh (inv_pos.mpr (hr' p))) (hw p)
    have ha' : (fun p => a p+w p) = a := by funext p; simp [hW p]
    simpa [slotStep,hzero,ha'] using hold
  · have hM : 0<M := Nat.pos_of_ne_zero hzero
    have hj : 0 < ceilNat (j0*k) k0 := by
      have h := le_ceilNat_mul (j0*k) k0 hk0
      by_contra! hh
      have hz : ceilNat (j0*k) k0=0 := by omega
      rw [hz,zero_mul] at h
      exact (Nat.not_lt_of_ge h) (Nat.mul_pos hj0 hk)
    simp only [slotStep,hzero,ite_false]
    exact blockArray_valid P r H (50/193) (601/1000) 10000000 (compactC r symbol) a w k _
      (alphaPrice M) _ cap hk hj hr (by norm_num [ordinaryU]) (by norm_num [ordinaryU]) (by norm_num)
      (by norm_num) ha hw ha1 (fun p hp => (hshift p hp).trans (rounded_shift hk0 hk))
      (slotMass_nonneg M) (alphaPrice_bound M halpha) (slot_mass_bound r w hmass)
      (slot_weighted_bound r hr' w terminal hk0 hk hM hw hshift hmass hweighted) hold
      (fun x β _ _ => cap_valid r hr' symbol hv hcard H (601/1000) (50/193) x β _ ha1)

end
end Second.Flow.Compact
