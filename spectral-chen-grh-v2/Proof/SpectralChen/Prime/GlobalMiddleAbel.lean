import SpectralChen.Transfer.GlobalResolventSquare
import SpectralChen.Reflection.GlobalOrderedGridTail
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Abel summation for exact prime-square marks. The exponential tail
is charged against a bound on every initial interval, including the last. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open Finset Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {u v t δ : ℝ}

def Initial (u δ : ℝ) : Prop := ∀ t : ℝ, u ≤ t → ∀ s : Finset ℕ,
  (∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp t) →
  ∑ p ∈ s, 1 / ((p:ℝ)-1) ≤ log (t/u)+δ

def rem (u δ t : ℝ) := ((t-u)/u+δ+1/u)*exp (-t)

theorem Initial.line (h : Initial u δ) (hu : 0 < u) (ht : u ≤ t)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp t) :
    ∑ p ∈ s, 1 / ((p:ℝ)-1) ≤ (t-u)/u + δ := by
  have ht0 : 0 < t := hu.trans_le ht
  rw [sub_div,div_self hu.ne']
  exact (h _ ht s hs).trans (add_le_add (log_le_sub_one_of_pos (by positivity)) le_rfl)

theorem rem_decay (hu : 0 < u) (ht : t ≤ v) (δ : ℝ) :
    ((t-u)/u+δ)*(exp (-t)-exp (-v)) ≤ rem u δ t - rem u δ v := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (v-t)) (exp_pos (-v)).le
  rw [←exp_add,show v-t+-v = -t by ring] at hh
  unfold rem
  linarith only [div_le_div_of_nonneg_right hh hu.le,
    show ((v-t+1)*exp (-v))/u = ((v-u)/u-(t-u)/u+1/u)*exp (-v) by ring,
    show exp (-t) / u = (1/u)*exp (-t) by ring]

theorem Initial.cut (h : Initial u δ) (hu : 0 < u) (hv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, (1 / ((p:ℝ)-1) - 1/(p:ℝ))) ≤
      rem u δ u - rem u δ v + (∑ p ∈ s, 1 / ((p:ℝ)-1))*exp (-v) := by
  induction s using Finset.induction_on_max generalizing v with
  | empty =>
    have hd : 0 ≤ δ := by
      have hx := h u le_rfl ∅ (by simp)
      simpa [div_self hu.ne'] using hx
    have hm := rem_decay hu hv δ
    rw [sub_self,zero_div,zero_add] at hm
    rw [sum_empty,sum_empty,zero_mul,add_zero]
    exact (mul_nonneg hd (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hv)))).trans hm
  | insert p s hm ih =>
    obtain ⟨hp,hl,hh⟩ := hs p (mem_insert_self _ _)
    have hp' : 0 < (p:ℝ) := (exp_pos _).trans hl
    have ht : u ≤ log p := ((lt_log_iff_exp_lt hp').mpr hl).le
    have htv : log p ≤ v := (log_le_iff_le_exp hp').mpr hh
    have hs' : ∀ q ∈ insert p s, q.Prime ∧ exp u < (q:ℝ) ∧ (q:ℝ) ≤ exp (log p) := by
      intro q hq
      refine ⟨(hs q hq).1,(hs q hq).2.1,?_⟩
      rw [exp_log hp']
      exact_mod_cast (mem_insert.mp hq).elim le_of_eq (fun hx => (hm q hx).le)
    have hc := ih ht (fun q hq => hs' q (mem_insert_of_mem hq))
    have hd := (mul_le_mul_of_nonneg_right (h.line hu ht _ hs')
      (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg htv)))).trans (rem_decay hu htv δ)
    have hx : 1/((p:ℝ)-1)-1/(p:ℝ) = 1/((p:ℝ)-1)*exp (-log p) := by
      have hl' : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
      rw [exp_neg,exp_log hp']
      field_simp
      ring
    have hn : p ∉ s := fun hh => (hm p hh).false
    rw [sum_insert hn] at hd
    rw [sum_insert hn,sum_insert hn,hx]
    linarith only [hc,hd]

theorem Initial.square (h : Initial u δ) (hu : 0 < u) (hv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, (1 / ((p:ℝ)-1) - 1/(p:ℝ))) ≤ (1/u+δ)*exp (-u) := by
  have ht := h.cut hu hv s hs
  have hs' := mul_le_mul_of_nonneg_right (h.line hu hv _ hs) (exp_pos (-v)).le
  simp only [rem,sub_self,zero_div,zero_add] at ht
  linarith only [ht,hs',show 0 ≤ 1/u * exp (-v) by positivity]

theorem initial_high (g : GRH) (hu : 9.875 ≤ u) : Initial u 0.003 := by
  intro v hv s hs
  have he : 2000 ≤ exp u := by
    have hx := log_bound (a:=79) (b:=8) (x:=2000) (by decide) (by decide) (by decide +kernel)
    norm_num at hx
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<2000)).mp (by linarith)
  have he' : exp u ≤ exp v := exp_le_exp.mpr hv
  have hr := SignedReflection.Reciprocal.reciprocal_tail
    (by norm_num : (0:ℝ) < 1000) (show 1000 ≤ exp v by linarith)
    s (fun p hp => ⟨by linarith only [he,(hs p hp).2.1],(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  linarith only [hr,Grid.T15 g hu hv s hs, show 0 ≤ 1/exp v by positivity]

theorem outer_charge (g : GRH) (hu : 11 ≤ u) (hv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, (1 / ((p:ℝ)-1) - 1/(p:ℝ))) ≤ 0.1*exp (-u) := by
  apply ((initial_high g (show 9.875 ≤ u by linarith)).square (by linarith) hv s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11) hu]) (exp_pos _).le

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.outer_charge
