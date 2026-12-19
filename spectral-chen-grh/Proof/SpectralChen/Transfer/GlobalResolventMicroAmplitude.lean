import SpectralChen.Transfer.GlobalResolventMicroMeasured
import SpectralChen.Transfer.GlobalResolventMiddleSpectrum
import SpectralChen.Transfer.GlobalResolventFiniteCost

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Finset SignedStep
open SpectralChen.Intervals.Rows.Ordered
open Middle (rest mask_split)

def anchor (I : List ℕ) := if I = I.dropLast ++ [3] then 3 else 1
def term (R : Tariff) (G u y : ℝ) (i : ℕ) :=
  R.moment (u + log i) *
    (√R.S*exp (-y) + (√R.W*exp (-G/2))/√i * exp (-y/2))
def charge (R : Tariff) (M G u y : ℝ) (I : List ℕ) :=
  (1.00001*1.5*R.H/(v I*M)) * expand (term R G u y) (rest I) (anchor I)

variable {c : Cell} {N : ℕ} {R : Tariff} {P I J A : List ℕ} {C M key t w G u : ℝ}

theorem payment {d i : ℕ} {y : ℝ} (h : R.Nonneg) (hn : 0 < N) (hd : 0 < d)
    (ht : t ≤ log N/2) (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d)
    (hC : 0 ≤ C) (hM : 0 < M) (hv : 0 < v I) (hu : 0 ≤ u) :
    (1.00001 / v I * (d/(C*M))) * scaled R c N u C i d ≤
      (1.00001*1.5*R.H/(v I*M)) * term R G u y i := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hm := h.positive (add_nonneg hu (log_natCast_nonneg i))
  have hH := h.height
  have hW := h.spacing
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg R.S))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ √R.W / √i))
  unfold term scaled Tariff.kernel
  have he : √(R.W*exp (c.b-2*c.Y)/i/d) = √R.W/√i * √(exp (c.b-2*c.Y)/d) := by
    rw [show R.W*exp (c.b-2*c.Y)/i/d = (R.W/i)*(exp (c.b-2*c.Y)/d) by ring,
      sqrt_mul (by positivity),sqrt_div (by positivity)]
  rw [he]
  rw [show -(G+y)/2 = -G/2 + -y/2 by ring,exp_add] at hmul
  by_cases hc : C = 0
  · rw [hc]
    simp only [zero_mul,div_zero,mul_zero]
    positivity
  have hC' := hC.lt_of_ne (Ne.symm hc)
  have hs := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ 1.00001*1.5*R.H/(v I*M)*R.moment (u+log i) by positivity)
  apply le_trans _ (hs.trans_eq (by ring))
  apply le_of_eq
  field_simp
  <;> ring

namespace Input
variable {F : ℕ → ℝ} (h : Input c N P C M)
include h

theorem amplitude {K : List ℕ} (hL : 21 ≤ log N)
    (hb : ProductBound N (restrictBy (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K)) (prefixMask N I)) A F)
    (hf : ModulusCost F) (he : P = J ++ (I ++ K)) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) (I ++ K) A| ≤
      (1.00001 / v (I ++ K) * (A.prod / (C*M))) * F A.prod := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have ht : (A ++ I ++ K).Sublist P := by rw [he,List.append_assoc]; exact ha.append (List.Sublist.refl _)
  have hs := (List.sublist_append_left (A++I) K).trans ht
  have hi : (I ++ K).Sublist P := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist P := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v (I ++ K) := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=[]) (J:=[]) hf D h.large (by simp)
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hA) (by simp) 1
  simp only [restrictBy_apply,bits,List.map_nil,List.prod_nil,mul_one,prefixMask,List.length_nil,
    pow_zero,one_mul] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 21 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / (C*0.2814) := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v (I ++ K) * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mask_split I K]
  have hu' : |(reflection c N - reflectedRef c N P) (fun ω => (prefixMask N I ω * prefixMask N K ω) * packet (hit N) g D.lam 1 A ω)| ≤ (1 + 4 * D.lam 1) * F A.prod := by
    refine le_trans (le_of_eq ?_) hu
    congr 2
    funext ω
    ring
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu' (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)



theorem cost_bound (r : Prices R c N P C)
    (he : P = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (ht : t ≤ log N/2) (hg : G ≤ t-c.b+2*c.Y) (hu : t-k*w ≤ u) :
    |value (reflectedSample c N P key C) (M/0.2814) I A| ≤ charge R M G u (k*w) I := by
  have hA : A.Sublist P := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have hlog : log A.prod ≤ u := by linarith only [hk,hu]
  have hu' := (log_natCast_nonneg _).trans hlog
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have hi : I.Sublist P := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hs : ∃ K, (K = [] ∨ K = [3]) ∧ I = rest I ++ K ∧ anchor I = K.prod := by
    unfold rest anchor
    split
    · exact ⟨[3],Or.inr rfl,by assumption,by simp⟩
    · exact ⟨[],Or.inl rfl,by simp,by simp⟩
  obtain ⟨K,hK,he',hd⟩ := hs
  have hfull : P = J ++ (rest I ++ K) := by rw [←he',he]
  have hf : ∀ i, ModulusCost (scaled R c N u C i) :=
    fun i => scale_cost (r.nonneg.cost c N i hu') hC.le
  have hm : (rest I).Sublist P := by
    rw [hfull]; exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hb := h.amplitude (key:=key) r.large
    (expand_product (h.nodup.sublist hm) hf (fun L X => h.measured (L:=L) (X:=X) r hfull ha hlog hK))
    (bundle_cost hf _ _) hfull ha
  rw [←he'] at hb
  apply hb.trans
  unfold charge bundle
  rw [hd]
  exact expand_le (by positivity)
    (fun j _ => payment r.nonneg h.positive hpos ht hg hk hC.le hM hv hu')
    (by rcases hK with rfl|rfl <;> simp)
    (fun p hp => (h.primes p (hm.subset hp)).1.pos)

end Input
end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Input.cost_bound
