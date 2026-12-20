import Second.Early.Profile

/-! Soundness of the replay with source offers, at every actual
coordinate and for every primitive budget β in its whole interval. -/
noncomputable section
namespace Second.Early

open Second.Flow
open Finset Real
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mask_insert_update (I : Finset ι) (p : ι) (hp : p ∉ I) :
    Function.update (maskAmplitude I) p (maskAmplitude I p+1) =
      maskAmplitude (insert p I) := by
  funext q
  by_cases h : q=p
  · subst q
    simp [maskAmplitude,hp]
  · simp [Function.update_of_ne h,mem_insert,h,maskAmplitude]

theorem cap_valid (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (L c x β : ℝ) (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) :
    SupportBound r L (50/193) c 10000000 x β (-1) (compactC r symbol) a (Config.cap.eval β) := by
  have h := compact_negative_cap r hr symbol hv hc L (50/193) c x β a ha
  have hcap : (10005/10000:ℝ) ≤ Config.cap.eval β := by
    unfold Config.cap AffineNat.eval
    simp only [Nat.cast_zero,zero_div,mul_zero,add_zero]
    apply (le_div_iff₀ priceScale_real_pos).2
    have hh := ceilNat_le_real (10005*priceScale) 10000 (by norm_num)
    push_cast at hh
    linarith only [hh]
  intro S hS R a' ha'
  exact (h S hS R a' ha').trans hcap

theorem source_valid (c : Config) (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (hk : 0 < c.k) (hfast : c.fastValid)
    (I : Finset ι) {gate i : ℕ} (hi : i ≤ c.H) (hgate : gate ≤ i)
    (hcost : cost r I ≤ gate/(c.k:ℝ)) (b : Bool) :
    AffineValid r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude I) c.k b i (c.sourcePrice I.card gate i) := by
  intro β hβ hβ' S hS R a' ha'
  have hcost' : cost r I ≤ (i:ℝ)/c.k := hcost.trans (div_le_div_of_nonneg_right (show (gate:ℝ) ≤ i by exact_mod_cast hgate) (by positivity))
  have h := compact_short_price r hr symbol hv hc c.realH (50/193) c.realCenter
    ((i:ℝ)/c.k) β I hβ hcost' (signValue b) (by rw [signValue_abs])
  have h0 := h S hS R a' ha'
  let br : ℝ := c.realCenter+(50/193:ℝ)*((c.H:ℝ)/c.k-(i:ℝ)/c.k+(gate:ℝ)/(2*c.k))
  have hle : c.realCenter+(50/193:ℝ)*(c.realH/2-(i:ℝ)/c.k+cost r I/2) ≤ br := by
    have hh : cost r I/2 ≤ (gate:ℝ)/(2*c.k) := by
      calc
        _ ≤ ((gate:ℝ)/c.k)/2 := div_le_div_of_nonneg_right hcost (by norm_num)
        _ = _ := by ring
    have hH : c.realH/2 = (c.H:ℝ)/c.k := by unfold Config.realH; ring
    rw [hH]
    unfold br
    linarith only [hh]
  have h1 : β*(1000002/1000000:ℝ)*6*exp (-(i:ℝ)/c.k)*2^I.card*
      (c.realCenter+50/193*(c.realH/2-(i:ℝ)/c.k+cost r I/2)) ≤
      β*(1000002/1000000:ℝ)*6*exp (-(i:ℝ)/c.k)*2^I.card*br :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hprice : (1000002/1000000:ℝ)*6*exp (-(i:ℝ)/c.k)*2^I.card*br ≤
      ((c.sourcePrice I.card gate i).c1:ℝ)/priceScale := by
    by_cases hbr : 0 ≤ br
    · exact source_price_major c hk hi hfast hbr
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hbr)).trans (by positivity)
  have hh := mul_le_mul_of_nonneg_left hprice hβ.le
  have he : (c.sourcePrice I.card gate i).eval β = β*((c.sourcePrice I.card gate i).c1:ℝ)/priceScale := by
    unfold AffineNat.eval Config.sourcePrice
    simp
    ring
  rw [he]
  have h0' : signValue b*centered r S (observable r (compactC r symbol) R a') ≤
      β*(1000002/1000000:ℝ)*6*exp (-(i:ℝ)/c.k)*2^I.card*
      (c.realCenter+50/193*(c.realH/2-(i:ℝ)/c.k+cost r I/2)) := by
    simpa only [neg_div] using h0
  refine h0'.trans (h1.trans ?_)
  convert hh using 1 <;> ring

theorem initial_valid (c : Config) (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (hk : 0 < c.k) (hfast : c.fastValid) :
    c.initial.Valid r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude ∅) c.k := by
  apply Grid.valid_ofFn
  intro b i hi
  have hprice := source_valid c r hr symbol hv hc hk hfast ∅ hi (Nat.zero_le i)
      (by simp [cost]) b
  rw [card_empty] at hprice
  cases b
  · exact hprice
  · simp only [ite_true]
    apply affine_choose_valid
    · intro β hβ hβ'
      exact cap_valid r hr symbol hv hc c.realH c.realCenter _ β _ (fun p => by simp [maskAmplitude])
    · exact hprice

theorem step_valid (c : Config) (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (hk : 0 < c.k) (hfast : c.fastValid)
    (I : Finset ι) (p : ι) (hp : p ∉ I) (t : Tick) (ht : t.valid c.k)
    (hval : r p = (t.prime:ℝ)-2)
    (hgate : I.card+1 ≤ c.limit → cost r (insert p I) ≤ (t.gate:ℝ)/c.k)
    (g : Grid c.H) (hg : g.Valid r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude I) c.k) :
    (c.step (I.card+1) t g).Valid r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude (insert p I)) c.k := by
  have hshift : Real.log (r p+2) ≤ (t.shift:ℝ)/c.k := by
    rw [hval,sub_add_cancel]
    exact SpectralChen.Resolvent.Finite.log_bound (by have := ht.1; omega) hk ht.2.2.1
  have hα : (1:ℝ)*((r p)⁻¹/flowU) ≤ t.alpha/priceScale := by
    rw [hval,one_mul]
    exact tick_alpha_bound ht.1
  have hbeta : attenuation r p flowU (t.shift/c.k:ℝ) ≤ t.beta c.k/priceScale := by
    unfold attenuation
    rw [hval]
    simpa only [neg_div] using tick_beta_bound hk ht
  have hn : ∀ q, 0 ≤ maskAmplitude I q := by intro q; unfold maskAmplitude; split <;> norm_num
  have hmax : ∀ q, maskAmplitude I q ≤ 1 := by intro q; unfold maskAmplitude; split <;> norm_num
  have hmax' : ∀ q, Function.update (maskAmplitude I) p (maskAmplitude I p+1) q ≤ 1 := by
    rw [mask_insert_update I p hp]
    intro q
    unfold maskAmplitude
    split <;> norm_num
  have hnew := Grid.advance_valid (g:=g) p Config.cap hk ht.2.1 (hr p)
    flowU_range.1 flowU_range.2 (by norm_num : 0 ≤ (50/193:ℝ)) hn (δ:=1) zero_le_one
    hshift hα hbeta ht.2.2.2 hg
    (fun x β _ _ => cap_valid r hr symbol hv hc c.realH c.realCenter x β _ hmax)
    (fun x β _ _ => cap_valid r hr symbol hv hc c.realH c.realCenter x β _ hmax')
  rw [mask_insert_update I p hp] at hnew
  unfold Config.step
  apply Grid.offer_valid _ hnew
  intro b i q hi hq
  unfold Config.offer at hq
  split at hq
  · rename_i h
    injection hq with hq'
    subst q
    have hprice := source_valid c r hr symbol hv hc hk hfast (insert p I) hi h.2
      (hgate h.1) b
    rw [card_insert_of_notMem hp] at hprice
    exact hprice
  · contradiction

def ScheduleOK (c : Config) (r : ι → ℝ) (I : Finset ι) : List (ι × Tick) → Prop
  | [] => True
  | (p,t)::ts => p ∉ I ∧ t.valid c.k ∧ r p = (t.prime:ℝ)-2 ∧
      (I.card+1 ≤ c.limit → cost r (insert p I) ≤ (t.gate:ℝ)/c.k) ∧
      ScheduleOK c r (insert p I) ts

def endSet (I : Finset ι) : List (ι × Tick) → Finset ι
  | [] => I
  | (p,_)::ts => endSet (insert p I) ts

theorem replay_valid (c : Config) (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (hk : 0 < c.k) (hfast : c.fastValid)
    (I : Finset ι) (schedule : List (ι × Tick)) (hok : ScheduleOK c r I schedule)
    (g : Grid c.H) (hg : g.Valid r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude I) c.k) :
    (c.replay I.card (schedule.map Prod.snd) g).Valid r c.realH (50/193) c.realCenter
      10000000 (compactC r symbol) (maskAmplitude (endSet I schedule)) c.k := by
  induction schedule generalizing I g with
  | nil => exact hg
  | cons h ts ih =>
    rcases h with ⟨p,t⟩
    obtain ⟨hp,ht,hval,hgate,hok'⟩ := hok
    have hnew := step_valid c r hr symbol hv hc hk hfast I p hp t ht hval hgate g hg
    have h := ih (insert p I) hok' (c.step (I.card+1) t g) hnew
    rw [card_insert_of_notMem hp] at h
    exact h

theorem profile_valid (c : Config) (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (hk : 0 < c.k) (hfast : c.fastValid)
    (schedule : List (ι × Tick)) (hok : ScheduleOK c r ∅ schedule)
    (hall : endSet ∅ schedule = univ) :
    (c.profile (schedule.map Prod.snd)).Valid r c.realH (50/193) c.realCenter
      10000000 (compactC r symbol) (fun _ => 1) c.k := by
  have h := replay_valid c r hr symbol hv hc hk hfast ∅ schedule hok c.initial
    (initial_valid c r hr symbol hv hc hk hfast)
  rw [hall] at h
  have he : maskAmplitude (Finset.univ : Finset ι) = fun _ => (1:ℝ) := by
    funext p
    simp [maskAmplitude]
  rw [he] at h
  simpa [Config.profile] using h

end Second.Early


