import Second.Flow.InfiniteSupport
import Chen.Estimates.Common.ReciprocalClock

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exp_184_margin : (256:ℝ)*(1000002/1000000)*4600/(13/1000) ≤ Real.exp (184/10) := by
  calc
    _ ≤ (2718/1000:ℝ)^18*(14/10) := by norm_num
    _ ≤ (Real.exp 1)^18*Real.exp (4/10) := by
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 18)
      · linarith [Real.add_one_le_exp (4/10)]
      · norm_num
      · positivity
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; norm_num

lemma infinite_source_factor {L : ℝ} (hL : 4600 ≤ L) :
    (256:ℝ)*(1000002/1000000)*L*Real.exp (-(4/1000:ℝ)*L) ≤ 13/1000 := by
  have hscale : L ≤ 4600*Real.exp ((4/1000:ℝ)*(L-4600)) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((4/1000:ℝ)*(L-4600))) (by norm_num : (0:ℝ)≤4600)
    linarith
  have hp := mul_le_mul_of_nonneg_right hscale (Real.exp_pos (-(4/1000:ℝ)*L)).le
  rw [mul_assoc,← Real.exp_add,show (4/1000:ℝ)*(L-4600)+(-(4/1000:ℝ)*L) = -(184/10) by ring] at hp
  have hmargin : (256:ℝ)*(1000002/1000000)*4600*Real.exp (-(184/10)) ≤ 13/1000 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have he := exp_184_margin
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<13/1000)] at he
    linarith only [he]
  calc
    _ = (256:ℝ)*(1000002/1000000)*(L*Real.exp (-(4/1000:ℝ)*L)) := by ring
    _ ≤ (256:ℝ)*(1000002/1000000)*(4600*Real.exp (-(184/10))) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = 256*(1000002/1000000)*4600*Real.exp (-(184/10)) := by ring
    _ ≤ _ := hmargin

/-- The seven-source price I2 from the exact I1 Fourier constraints. -/
theorem infinite_source (r : ι → ℝ) (hr : ∀ p, 0 < r p) (C : Finset ι → ℝ)
    (L k D x : ℝ) (hL : 4600 ≤ L) (hx : 0 ≤ x) (I7 : Finset ι) (hI : I7.card=7)
    (hgate : cost r I7 ≤ k) (hk : k ≤ (4/1000:ℝ)*L)
    (hC : ∀ A, |C A| ≤ 1000002/1000000) (σ : ℝ) (hσ : |σ| ≤ 1) :
    InfiniteSupport r L k D x 1 σ C (prefixAmplitude I7 []) ((13/1000:ℝ)*Real.exp (-x)) := by
  rw [infinite_support_pos r L k D x 1 σ hx]
  have h := short_source r (2*((496/1000:ℝ)*L+k)) (50/193) (601/1000) D (x+k)
    (1*Real.exp (k-(4/1000:ℝ)*L)) σ C I7 hr (by positivity) hσ (by norm_num) hC (by linarith)
  intro S hS R lam hlam
  have ha : InAmplitude (maskAmplitude I7) lam := by simpa [prefixAmplitude] using hlam
  have hp := h S hS R lam ha
  have hbr : 601/1000+(50/193:ℝ)*((496/1000)*L-x+cost r I7/2) ≤ L/3 := by linarith
  have he : Real.exp (k-(4/1000:ℝ)*L)*Real.exp (-(x+k)) =
      Real.exp (-(4/1000:ℝ)*L)*Real.exp (-x) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hprice :
      (1*Real.exp (k-(4/1000:ℝ)*L))*(1000002/1000000)*6*Real.exp (-(x+k))*(2:ℝ)^I7.card*
        (601/1000+(50/193:ℝ)*(2*((496/1000:ℝ)*L+k)/2-(x+k)+cost r I7/2)) ≤
          (13/1000:ℝ)*Real.exp (-x) := by
    rw [hI]
    calc
      _ = ((1000002/1000000:ℝ)*6*128*Real.exp (-(4/1000:ℝ)*L)*Real.exp (-x))*
        (601/1000+(50/193:ℝ)*((496/1000)*L-x+cost r I7/2)) := by
        linear_combination ((1000002/1000000:ℝ)*6*128*(601/1000+(50/193:ℝ)*((496/1000)*L-x+cost r I7/2)))*he
      _ ≤ ((1000002/1000000:ℝ)*6*128*Real.exp (-(4/1000:ℝ)*L)*Real.exp (-x))*(L/3) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = ((256:ℝ)*(1000002/1000000)*L*Real.exp (-(4/1000:ℝ)*L))*Real.exp (-x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (infinite_source_factor hL) (Real.exp_pos _).le
  exact hp.trans hprice

/-- A generic prime-product clock at the scale B=1.0051 Z v for the processed
prefix. This uses only the reciprocal prime dimension theorem. -/
lemma clock_from_dimension (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) {Z v v7 B : ℝ}
    (G : SignedReflection.Targets.GRH) (hZ : 200 ≤ Z) (hv : 0 < v) (hv7 : 0 < v7) (hB : B=(10051/10000:ℝ)*Z*v)
    (I : List ι) (n : ι → ℕ) (hprime : ∀ p ∈ I, (n p).Prime ∧ 21 ≤ n p ∧ (n p:ℝ) ≤ Real.exp Z)
    (hrn : ∀ p ∈ I, r p+2 = (n p:ℝ))
    (hsorted : I.Pairwise (fun a b => n b < n a))
    (hcomp : ∀ p J K, I = J++p::K →
      v = dimension r v7 K * SignedReflection.Reciprocal.Clock.W (((p::J).map n).toFinset)) :
    ClockOK r v7 B I := by
  classical
  intro p J K he
  have hpI : p ∈ I := by simp [he]
  obtain ⟨hp,hn,hpz⟩ := hprime p hpI
  have hlog : Real.log (n p:ℝ) ≤ Z := (Real.log_le_iff_le_exp (by positivity)).2 hpz
  have hpair := (List.pairwise_append.mp (by rw [←he]; exact hsorted)).2.2
  have hS : ∀ q ∈ ((p::J).map n).toFinset, q.Prime ∧ 21 ≤ q ∧ n p ≤ q ∧ (q:ℝ) ≤ Real.exp Z := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨hp,hn,le_rfl,hpz⟩
    · have hpa := hpair a ha p List.mem_cons_self
      have hprimea := hprime a (by simp [he,ha])
      exact ⟨hprimea.1,hprimea.2.1,hpa.le,hprimea.2.2⟩
  have hclock := SignedReflection.Reciprocal.Clock.bound G hZ (Or.inr ⟨hp,hn⟩) hlog _ hS
  rw [SignedReflection.Reciprocal.Clock.weight,if_neg (by omega : n p ≠ 19)] at hclock
  have hd := dimension_pos r (fun p => lt_of_lt_of_le zero_lt_one (hr p)) hv7 K
  have h := mul_lt_mul_of_pos_right hclock hd
  rw [hrn p hpI,hB,hcomp p J K he]
  have hZ0 : 0 ≤ Z := by linarith
  have hw : 0 ≤ SignedReflection.Reciprocal.Clock.W (((p::J).map n).toFinset) :=
    (SignedReflection.Reciprocal.Clock.W_pos (fun q hq => by have := (hS q hq).2.1; omega)).le
  nlinarith [mul_nonneg (mul_nonneg hZ0 hd.le) hw]

end
end Second.Flow
