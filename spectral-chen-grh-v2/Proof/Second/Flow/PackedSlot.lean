import Second.Flow.CompactSlot
import Second.Flow.PackedBlockSound

namespace Second.Flow.Compact

open Finset Real
open SpectralChen.Lanes (lim)
open scoped Classical
noncomputable section

def packedSlot (n K k : ℕ) (P : BlockGrid) (j0 M : ℕ) (terminal : Bool) : Bool × BlockGrid :=
  if M=0 then (P.ok n,P) else
    let j := ceilNat (j0*k) K
    let b := slotAttenuation j0 K j k M terminal
    let α := alphaPrice M
    let res := BlockGrid.checkedRun n j α b cap P
    (P.ok n && decide (2*S*coarseMass M+α^2≤2*S*α ∧ α≤2*S) && res.1,res.2)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem packedSlot_valid (P : BlockGrid) (n : ℕ) (r : ι→ℝ) (hr : ∀ p,1≤r p)
    (symbol : Bool) (hv : (1/1000:ℝ)≤vacant r ∅) (hcard : (Fintype.card ι:ℝ)≤exp 460)
    (H : ℕ) (a w : ι→ℝ) (K k j0 M : ℕ) (terminal : Bool)
    (hK : 0<K) (hk : 0<k) (hj0 : 0<j0)
    (ha : ∀ p,0≤a p) (hw : ∀ p,0≤w p) (ha1 : ∀ p,a p+w p≤1)
    (hshift : ∀ p,0<w p→log (r p+2)≤(j0:ℝ)/K)
    (hmass : (∑ p,w p*(r p)⁻¹)≤(M:ℝ)/S)
    (hweighted : j0≤13*K → terminal=false →
      (∑ p,w p*(r p)⁻¹*(r p+1))≤
        (∑ l ∈ Ioc (max 153 ((j0-1)*(32/K))) (j0*(32/K)), Atoms.table l:ℕ)/(10^14:ℝ))
    (hcheck : (packedSlot n K k P j0 M terminal).1=true)
    (hold : P.Valid n r H (50/193) (601/1000) 10000000 (compactC r symbol) a k) :
    (packedSlot n K k P j0 M terminal).2.Valid n r H (50/193) (601/1000) 10000000 (compactC r symbol)
      (fun p=>a p+w p) k := by
  have hr' : ∀ p,0<r p := fun p=>zero_lt_one.trans_le (hr p)
  by_cases hzero : M=0
  · have hW : ∀ p,w p=0 := by
      intro p
      have hterm := Finset.single_le_sum (s:=univ) (f:=fun p => w p*(r p)⁻¹)
        (fun p _ => mul_nonneg (hw p) (inv_nonneg.mpr (hr' p).le)) (mem_univ p)
      rw [hzero] at hmass
      simp at hmass
      have hh : w p*(r p)⁻¹≤0 := hterm.trans hmass
      exact le_antisymm (nonpos_of_mul_nonpos_left hh (inv_pos.mpr (hr' p))) (hw p)
    have ha' : (fun p=>a p+w p)=a := by funext p; simp [hW p]
    simpa [packedSlot,hzero,ha'] using hold
  · have hM : 0<M := Nat.pos_of_ne_zero hzero
    let j := ceilNat (j0*k) K
    let b := slotAttenuation j0 K j k M terminal
    let α := alphaPrice M
    have hj : 0<j := by
      have h := le_ceilNat_mul (j0*k) K hK
      by_contra! hh
      have hz : j=0 := by omega
      change j0*k≤j*K at h
      rw [hz,zero_mul] at h
      exact (Nat.not_lt_of_ge h) (Nat.mul_pos hj0 hk)
    have hb : b≤S := by unfold b slotAttenuation; exact min_le_left _ _
    simp only [packedSlot,hzero,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hcheck ⊢
    obtain ⟨⟨hfit,halpha,hm1⟩,hguard⟩ := hcheck
    have hres := BlockGrid.checkedRun_spec n j α b cap P
    rw [hres.1]
    have horig := BlockGrid.packed_block_support r H (50/193) (601/1000) 10000000
      (compactC r symbol) a w n k j α b cap P hk hj hr
      (by norm_num [ordinaryU]) (by norm_num [ordinaryU]) (by norm_num) (by norm_num)
      ha hw ha1 (fun p hp => (hshift p hp).trans (rounded_shift hK hk))
      (slotMass_nonneg M) (alphaPrice_bound M halpha) (slot_mass_bound r w hmass)
      (slot_weighted_bound r hr' w terminal hK hk hM hw hshift hmass hweighted)
      hm1 hb (by decide) (by decide) (BlockGrid.fit_of_ok hfit) (hres.2.symm ▸ hguard) hold
      (fun x β _ _ => cap_valid r hr' symbol hv hcard H (601/1000) (50/193) x β _ ha1)
    exact horig

end
end Second.Flow.Compact
