import Second.Early.ShortBesselData

/-! Real readings of the directed rational quantities used in the
short finite frame certificates. -/
namespace Second.Early
noncomputable section
open Real Finset Second.Frames
open SpectralChen.Resolvent.Finite (prec lower prec_pos inverse_bound lower_le)
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

theorem shortEligible_spec {X p : ℕ} : p∈shortEligible X ↔ 11<p ∧ p.Prime ∧ p≤X := by
  simp only [shortEligible,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  tauto

theorem shortEligible_nodup (X : ℕ) : (shortEligible X).Nodup := List.Nodup.filter _ List.nodup_range

theorem shortRootUp_read {x : ℚ} (hx : 0≤(x:ℝ)) : √(x:ℝ)≤(shortRootUp x:ℝ) := by
  let n:=⌊x*(shortScale:ℚ)^2⌋₊
  let s:=Nat.sqrt n
  have hn : x*(shortScale:ℚ)^2<(n:ℚ)+1 := Nat.lt_floor_add_one _
  have hs : n<(s+1)^2 := Nat.lt_succ_sqrt' _
  have hn' : (x:ℝ)*(shortScale:ℝ)^2<(n:ℝ)+1 := by exact_mod_cast hn
  have hs' : (n:ℝ)+1≤((s+1:ℕ):ℝ)^2 := by exact_mod_cast hs
  have h0 : (0:ℝ)<shortScale := by norm_num
  have hsq : (x:ℝ)≤(((s+1:ℕ):ℝ)/shortScale)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos h0)]
    linarith only [hn',hs']
  unfold shortRootUp
  push_cast
  change √(x:ℝ)≤((s:ℝ)+1)/shortScale
  rw [Nat.cast_add,Nat.cast_one] at hsq
  exact (sqrt_le_iff).mpr ⟨by positivity,hsq⟩

theorem shortUp_read (x : ℚ) : (x:ℝ)≤(shortUp x:ℝ) := by
  have h := Nat.le_ceil (x*(shortScale:ℚ))
  have hr : (x:ℝ)*(shortScale:ℝ)≤(⌈x*(shortScale:ℚ)⌉₊:ℝ) := by exact_mod_cast h
  unfold shortUp
  push_cast
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<shortScale)).mpr hr

theorem shortExpInv_read {a b : ℕ} (hb : 0<b) (h : 0<lower a b) :
    exp (-((a:ℝ)/b))≤(shortExpInv a b:ℝ) := by
  unfold shortExpInv
  push_cast
  apply (le_div_iff₀ (by exact_mod_cast h : (0:ℝ)<lower a b)).mpr
  rw [mul_comm]
  exact inverse_bound hb (by rw [Nat.mul_comm])

namespace ShortBesselRow

theorem moment2_read {r : ShortBesselRow} (h : r.good) (i : Fin 8) (hx : 0≤(r.mean i 2:ℝ)) :
    √(r.mean i 2:ℝ)≤(r.R2 i:ℝ) :=
  (shortRootUp_read hx).trans (by exact_mod_cast (h.2.1 i).1)

theorem moment4_read {r : ShortBesselRow} (h : r.good) (i : Fin 8) (hx : 0≤(r.mean i 4:ℝ)) :
    √(r.mean i 4:ℝ)≤(r.R4 i:ℝ) :=
  (shortRootUp_read hx).trans (by exact_mod_cast (h.2.1 i).2.1)

theorem variance_read {r : ShortBesselRow} (h : r.good) (i : Fin 8) : (r.R2 i:ℝ)^2≤(r.R4 i:ℝ) := by
  exact_mod_cast (h.2.1 i).2.2

theorem fee_read {r : ShortBesselRow} (h : r.good) : (r.price:ℝ)≤(r.rowFee:ℝ)/10^10 := by
  have hprice := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2.1
  push_cast at hprice
  have hfee : (r.fee:ℝ)≤100*r.rowFee := by exact_mod_cast h.2.2.2.2
  linarith only [hprice,hfee]

end ShortBesselRow
end
end Second.Early





