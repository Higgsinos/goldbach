import Second.Flow.ParameterBounds
import SpectralChen.Transfer.GlobalResolventStates

namespace Second.Flow

open SpectralChen.Resolvent
open Real
noncomputable section

/-- A finite collection of primitive support prices satisfies directed upper
steps. A state of the opposite sign may be represented by its negative value.
Each step is an inequality and retains the independent sign prices. -/
def DirectSteps (S : States) : Prop := ∀ b s e, (s,e) ∈ S → SpectralChen.Resolvent.x (start b) ≤ s →
  signed b e ≤ base s ∨ ∃ t a u c : ℝ,
    (t,a) ∈ S ∧ s < t ∧ t-1 ≤ u ∧ (c=0 ∨ (u,c) ∈ S) ∧ -c ≤ 1 ∧
    s*signed b e ≤ t*signed b a+(t-s)*signed (!b) c

lemma direct_cost_step (S : States) (b : Bool) {s t u c : ℝ}
    (hs : SpectralChen.Resolvent.x (start b) ≤ s) (hst : s ≤ t) (hu : t-1 ≤ u)
    (hc : c=0 ∨ (u,c) ∈ S) (hcap : -c ≤ 1) :
    budget S b t+(t-s)*signed (!b) c ≤ budget S b s := by
  have hbase : 1 ≤ s := by cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hs <;> linarith
  have h1 : s < cutoff b → signed (!b) c ≤ 1 := by
    cases b <;> norm_num [signed,cutoff,SpectralChen.Resolvent.x,start] at * <;> intros <;> linarith
  have h2 : cutoff b ≤ t → signed (!b) c ≤ envelope S (!b) (t-1) := by
    intro _
    rcases hc with rfl | hc
    · simpa [signed] using envelope_nonneg S (!b) (t-1)
    · exact le_envelope hc hu
  unfold budget
  rw [add_assoc]
  exact add_le_add (base_weight hbase hst) (remaining_step hst h1 h2)

lemma DirectSteps.weighted {S : States} (h : DirectSteps S) {b : Bool} {s e : ℝ}
    (he : (s,e) ∈ S) (hs : SpectralChen.Resolvent.x (start b) ≤ s) :
    s*signed b e ≤ budget S b s := by
  classical
  let bad := S.filter fun p => SpectralChen.Resolvent.x (start b) ≤ p.1 ∧ budget S b p.1 < p.1*signed b p.2
  by_contra! hbad
  obtain ⟨⟨v,w⟩,hp,hm⟩ := bad.exists_max_image Prod.fst ⟨(s,e),Finset.mem_filter.mpr ⟨he,hs,hbad⟩⟩
  obtain ⟨hp,hv,hw⟩ := Finset.mem_filter.mp hp
  change SpectralChen.Resolvent.x (start b) ≤ v at hv
  change budget S b v < v*signed b w at hw
  have hv0 : 0 ≤ v := by cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hv <;> linarith
  have hrem := remaining_nonneg S (!b) (cutoff b) v
  rcases h b v w hp hv with hw' | ⟨t,a,u,c,ha,ht,hu,hc,hcap,heq⟩
  · exact (not_le.mpr hw) ((mul_le_mul_of_nonneg_left hw' hv0).trans (le_add_of_nonneg_right hrem))
  have hold : t*signed b a ≤ budget S b t := by
    by_contra! hno
    exact (not_le.mpr ht) (hm (t,a) (Finset.mem_filter.mpr ⟨ha,hv.trans ht.le,hno⟩))
  have hcst := direct_cost_step S b hv ht.le hu hc hcap
  linarith only [hw,hold,heq,hcst]

lemma DirectSteps.envelope_bound {S : States} (h : DirectSteps S) {b : Bool} {s : ℝ}
    (hs : SpectralChen.Resolvent.x (start b) ≤ s) :
    envelope S b s ≤ base s+remaining S (!b) (cutoff b) s/s := by
  have hs0 : 0 < s := by cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hs <;> linarith
  have hrem := remaining_nonneg S (!b) (cutoff b) s
  have hb : 0 ≤ base s := by unfold base; positivity
  apply envelope_le (add_nonneg hb (div_nonneg hrem hs0.le))
  intro t e he hst
  have hm : budget S b t ≤ budget S b s := by
    have hm' := direct_cost_step S b hs hst (u := t-1) (c := 0) le_rfl (Or.inl rfl) (by norm_num)
    simpa [signed] using hm'
  have hw := (h.weighted he (hs.trans hst)).trans hm
  rw [← mul_div_cancel_right₀ (base s) hs0.ne',← add_div,le_div_iff₀ hs0]
  by_cases hy : 0 ≤ signed b e
  · unfold budget at hw
    linarith only [hw,mul_le_mul_of_nonneg_left hst hy]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hs0.le).trans (add_nonneg (mul_nonneg hb hs0.le) hrem)

lemma DirectSteps.readings {S : States} (h : DirectSteps S) : Readings (envelope S) where
  decreasing := fun b => (envelope_decreasing S b).antitoneOn _
  integrable := fun b => envelope_integrable S b _
  compact := envelope_compact S
  pos := by
    intro s hs
    have hx : SpectralChen.Resolvent.x (start false) ≤ s := by norm_num [SpectralChen.Resolvent.x,start]; exact hs
    have he : max 3 s-1 = max 2 (s-1) := by
      rcases le_total s 3 with h | h
      · rw [max_eq_left h,max_eq_left (by linarith)]; norm_num
      · rw [max_eq_right h,max_eq_right (by linarith)]
    simpa [base,remaining,cutoff,he] using h.envelope_bound hx
  neg := by
    intro s hs
    have hx : SpectralChen.Resolvent.x (start true) ≤ s := by norm_num [SpectralChen.Resolvent.x,start]; exact hs
    simpa [base,remaining,cutoff,max_eq_right hs,max_eq_right (sub_nonpos.mpr hs)] using h.envelope_bound hx

/-- The integer-certified scalar majorant applies to new directed spectral
support prices without invoking an arithmetic transfer. -/
lemma DirectSteps.at_grid {S : States} (h : DirectSteps S) {b : Bool} {s e : ℝ}
    (he : (s,e) ∈ S) {i : ℕ} (hi : start b ≤ i) (hi' : i ≤ 180)
    (hs : SpectralChen.Resolvent.x i ≤ s) : signed b e ≤ (points b i:ℝ)/1000000000 :=
  (le_envelope he le_rfl).trans (h.readings.at_grid hi hi' hs)

end
end Second.Flow
