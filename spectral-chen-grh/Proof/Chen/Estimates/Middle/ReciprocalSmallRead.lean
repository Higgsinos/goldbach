import SpectralChen.Transfer.GlobalResolventMiddleInput
import SpectralChen.Transfer.GlobalResolventFiniteRoot

noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
variable (c : Cell) {ξ a : ℝ}

theorem small_discarded (ha : 56 ≤ a) (hb : c.b ≤ 106)
    (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) (N : ℕ) :
    6*c.b*exp (ξ-a) / V N c.z ≤ 1/10^9 := by
  have he : exp (ξ-a+c.Z) ≤ 1 / (2:ℝ)^55 := by
    have hl : (2:ℝ)^55 ≤ exp (-(ξ-a+c.Z)) := by
      rw [←log_le_iff_le_exp (by positivity : 0<(2:ℝ)^55),log_pow]
      push_cast
      linarith only [ha,hx,hZ,log_two_lt_d9]
    rw [exp_neg, ← one_div] at hl
    rw [le_div_iff₀ (exp_pos _),mul_comm] at hl
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^55)).mpr hl
  rw [exp_add] at he
  have hc : 6*c.b*exp (ξ-a)*c.z ≤ 1/10^9 := by
    rw [mul_assoc,z]
    exact (mul_le_mul (by linarith : 6*c.b ≤ 6*106) he (by positivity)
      (by norm_num)).trans (by norm_num)
  rw [div_le_iff₀ (V_pos N c.z)]
  apply le_of_mul_le_mul_right _ (show 0 < c.z from exp_pos _)
  rw [mul_assoc _ (V N c.z),mul_comm (V N c.z)]
  exact hc.trans (le_mul_of_one_le_right (by norm_num) (weak_survival N hz))
end SpectralChen.Intervals.Rows.Ordered.Cell

namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep

variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}

namespace Input
variable {c : Cell} {C M a ξ : ℝ} (h : Input c N P C M)
include h

theorem reflected_reading
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    reflection c N (prefixMask N (P ++ seven)) ≤ C*v (P ++ seven)*M*(1+(U k).1) := by
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hm : 0 < M := by linarith only [h.lower]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hp := (hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,reflectedSample] using hk)).1
  have ha := h.reference_main (I:=P++seven) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : joint N (P++seven) [] = prefixMask N (P++seven) := by
    funext ω; simp [joint,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  have hf : (reflectedSample c N P key C).factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  simp only [value,E,SignedStep.measure,hf,packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (reflection c N (prefixMask N (P ++ seven)) -
    reflectedRef c N P (prefixMask N (P ++ seven))) / (v (P++seven)*(M/0.2814)) ≤ _ at hp
  field_simp at hp
  linarith only [ha,hp]

theorem triple_bound (hn : 4 ≤ N) (ha : 56 ≤ a) (ha' : a ≤ log N)
    (hl : log N ≤ c.b) (hb : c.b ≤ 106) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      1/10^9 + C*v (P ++ seven)*M*(1+(U k).1)/V N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u (P++seven) []
  have ht : c.Target N (exp ξ) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hmain := h.reflected_reading hc hk
  rw [reflection_eq] at hmain
  have hh := c.nonnegative_test hl (exp_pos ξ).le hpos ht
  apply (div_le_div_of_nonneg_right hh (B_pos hn _ _).le).trans
  rw [add_div]
  apply add_le_add
  · apply le_trans _ (c.small_discarded ha hb h.cutoff hZ hx N)
    have he : exp a ≤ N := (le_log_iff_exp_le hN).mp ha'
    rw [B,exp_sub]
    have := c.bpos
    field_simp
    exact he
  · apply le_trans _ (div_le_div_of_nonneg_right hmain hv.le)
    change c.L N F / B .first N c.z ≤ c.L N F / ((N:ℝ)/6) / V N c.z
    rw [B]
    exact le_of_eq (by ring)
end Input
end SpectralChen.Resolvent.Finite.Middle

#print axioms SpectralChen.Resolvent.Finite.Middle.Input.triple_bound
