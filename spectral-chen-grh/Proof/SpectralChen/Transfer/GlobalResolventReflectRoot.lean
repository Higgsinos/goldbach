import SpectralChen.Transfer.GlobalResolventReflectCap

noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos tripleWeight)
open Real

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P : List ℕ} {C key : ℝ}
    (h : ReflectInput c N P C)
include h

theorem endpoint (hl : 4600 ≤ log N) (hz : c.Z = 0.089 * log N) :
    c.b * exp (0.19 * log N) ≤ 0.000001 * B .first N c.z := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hw := Cell.weak_survival N h.cutoff
  have hv := V_pos N c.z
  have h1 : 6000000 * log N ≤ exp (0.721 * log N) := by
    have h2 : (2:ℝ)^34 ≤ exp (0.72 * log N) := by
      have hh : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
      apply (pow_le_pow_left₀ (by norm_num) hh 34).trans
      rw [← exp_nat_mul,exp_le_exp]
      norm_num
      linarith only [hl]
    have h3 : 0.001 * log N ≤ exp (0.001 * log N) := by
      linarith only [add_one_le_exp (0.001 * log N)]
    rw [show 0.721 * log N = 0.001 * log N + 0.72 * log N by ring,exp_add]
    exact le_trans (by norm_num; linarith only [hl])
      (mul_le_mul h3 h2 (by norm_num) (exp_pos _).le)
  have ha : 6000000 * log N * exp (0.19*log N) * c.z ≤ N := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
      (show 0 ≤ c.z from (exp_pos _).le)).trans
    rw [Cell.z,hz,←exp_add,←exp_add,show 0.721 * log N + 0.19 * log N + 0.089 * log N =
      log N by ring,exp_log hn]
  rw [h.height,B]
  have he : 0 ≤ log N * exp (0.19*log N) :=
    mul_nonneg (log_natCast_nonneg _) (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right ha hv.le,
    mul_le_mul_of_nonneg_left hw he]

theorem main_bound (hest : (reflectedSample c N P key C).Estimates)
    (hclock : key / v (P ++ seven) ≤ 1.005 * (0.19 * log N))
    (hratio : 0.2814 * C * v (P ++ seven) ≤ 0.134 * V N c.z) :
    reflection c N (prefixMask N (P ++ seven)) ≤ 0.192448 * V N c.z := by
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hk : 0 < key := hest.positive
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hL := h.large
  have hs : x 81 ≤ ((reflectedSample c N P key C).node P []).1 := by
    change x 81 ≤ (0.485*log N - (log (1:ℕ) + 0)) / (key/v (P++seven))
    rw [le_div_iff₀ (by positivity)]
    norm_num [x]
    linarith only [hL,hclock]
  have hp := hest.root (b:=false) (i:=81) (by decide) (by decide) hs
  have hpt : points false 81 = 434008401 := by decide +kernel
  rw [hpt] at hp
  have ha := h.reference_main (I:=P) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : Sample.mixed N P [] = prefixMask N (P++seven) := by
    funext ω; simp [Sample.mixed,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  let D := reflectedSample c N P key C
  have hf : D.factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  change D.E P [] / (1.005*v (P++seven)) ≤ (434008401:ℕ)/ (1000000000:ℝ) at hp
  simp only [Sample.E,SignedStep.measure,hf,SignedStep.packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (reflection c N (prefixMask N (P ++ seven)) -
    reflectedRef c N P (prefixMask N (P ++ seven))) / (1.005*v (P++seven)) ≤ _ at hp
  norm_num at hp
  field_simp at hp
  linarith only [hp,ha,hratio,V_pos N c.z]

theorem triple_bound (hl : 4600 ≤ log N) (hz : c.Z = 0.089 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp (0.19*log N))
    (hest : (reflectedSample c N P key C).Estimates)
    (hclock : key / v (P ++ seven) ≤ 1.005 * (0.19 * log N))
    (hratio : 0.2814 * C * v (P ++ seven) ≤ 0.134 * V N c.z) :
    tripleWeight .first N c.z c.y ≤ 0.192449 * B .first N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [Sample.mixed,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u P []
  have ht : c.Target N (exp (0.19*log N)) F := by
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
  have hmain := h.main_bound hest hclock hratio
  rw [reflection_eq,div_le_iff₀ (by have := h.positive; positivity)] at hmain
  apply (c.nonnegative_test (le_of_eq h.height.symm) (exp_pos _).le hpos ht).trans
  have hh := h.endpoint hl hz
  change c.L N F ≤ _ at hmain
  unfold B at hh ⊢
  linarith only [hh,hmain]

end ReflectInput
end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.ReflectInput.triple_bound
