import Second.Flow.InfiniteTree
import Second.Flow.GridPrice

namespace Second.Flow

open scoped BigOperators
open SpectralChen.Resolvent (start points)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def prefixAmplitude (I7 : Finset ι) (I : List ι) : ι → ℝ := maskAmplitude (I7∪I.toFinset)

lemma prefixAmplitude_nonneg (I7 : Finset ι) (I : List ι) (p : ι) : 0 ≤ prefixAmplitude I7 I p := by
  unfold prefixAmplitude maskAmplitude
  split <;> norm_num

lemma prefixAmplitude_le_one (I7 : Finset ι) (I : List ι) (p : ι) : prefixAmplitude I7 I p ≤ 1 := by
  unfold prefixAmplitude maskAmplitude
  split <;> norm_num

lemma prefixAmplitude_insert (I7 : Finset ι) (I : List ι) (p : ι) (hP : p ∉ I7) (hp : p ∉ I) :
    prefixAmplitude I7 (p::I) = Function.update (prefixAmplitude I7 I) p (prefixAmplitude I7 I p+1) := by
  funext q
  by_cases hq : q=p
  · subst q
    simp [prefixAmplitude,maskAmplitude,hP,hp]
  · simp [prefixAmplitude,maskAmplitude,hq]

lemma primeU_pos (r : ι → ℝ) (p : ι) (hr : 1 ≤ r p) : 0 < primeU r p := by
  unfold primeU
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity),one_mul]
  nlinarith

lemma primeU_lt_one (r : ι → ℝ) (p : ι) (hr : 1 ≤ r p) : primeU r p < 1 := by
  unfold primeU
  have h : 0 < 1/(100*(r p+2)^2) := by positivity
  linarith

lemma gamma_ge_one (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (I : List ι) : 1 ≤ gamma r I := by
  induction I with
  | nil => rfl
  | cons p I ih =>
    unfold gamma
    have h : 1 ≤ (primeU r p)⁻¹ := one_le_inv₀ (primeU_pos r p (hr p)) |>.mpr (primeU_lt_one r p (hr p)).le
    exact (le_mul_of_one_le_left (by linarith : 0 ≤ gamma r I) h).trans' ih

lemma infinite_feasible_mono_beta (r : ι → ℝ) (L k D x β β' : ℝ) (hβ : 0 < β)
    (hβ' : β ≤ β') (S : State ι → ℝ) (hS : InfiniteFeasible r L k D x β S) :
    InfiniteFeasible r L k D x β' S := by
  by_cases hx : 0 ≤ x
  · rw [infinite_feasible_pos r L k D x β' hx]
    rw [infinite_feasible_pos r L k D x β hx] at hS
    exact feasible_mono_beta _ _ _ _ _ _ _ _ S hS (by positivity)
      (mul_le_mul_of_nonneg_right hβ' (Real.exp_pos _).le)
  · exact ⟨hS.1,fun hn => False.elim (hx hn)⟩

lemma infinite_normalized_update (r : ι → ℝ) (p : ι) (hr : 1 ≤ r p)
    (I : List ι) (hγ : 0 ≤ gamma r I) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (1002/1000:ℝ)*gamma r I*a+((r p)⁻¹/primeU r p)*((1002/1000:ℝ)*gamma r I*a+(1002/1000:ℝ)*gamma r I*c) ≤
      (1002/1000:ℝ)*gamma r (p::I)*((a+primeG r p*c)/weight r p false) := by
  have hr' : 0 < r p := by linarith
  have hu : 0 < primeU r p := primeU_pos r p hr
  have hw : 0 < weight r p false := local_weight_pos r p hr' false
  have h1 : (r p)⁻¹*weight r p false = primeG r p := by
    simp [weight,primeG]
    field_simp
    ring
  have h2 : (primeU r p+(r p)⁻¹)*weight r p false ≤ 1 := by
    calc
      _ ≤ (1+(r p)⁻¹)*weight r p false := mul_le_mul_of_nonneg_right (by linarith [primeU_lt_one r p hr]) hw.le
      _ = 1 := by simp [weight]; field_simp; ring
  have he : (primeU r p+(r p)⁻¹)*weight r p false*a + ((r p)⁻¹*weight r p false)*c ≤ a+primeG r p*c := by
    rw [h1]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right h2 ha) le_rfl
  have hs : (a+((r p)⁻¹/primeU r p)*(a+c)) ≤ (primeU r p)⁻¹*((a+primeG r p*c)/weight r p false) := by
    apply le_of_mul_le_mul_right _ (mul_pos hu hw)
    calc
      _ = (primeU r p+(r p)⁻¹)*weight r p false*a + ((r p)⁻¹*weight r p false)*c := by field_simp; ring
      _ ≤ a+primeG r p*c := he
      _ = _ := by field_simp
  have hfinal := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1002/1000:ℝ)*gamma r I by positivity)
  simp only [gamma]
  linarith only [hfinal]

/-- The new directional numerical recurrence is a valid spectral price for
all amplitudes in each prefix, including the inactive modes. -/
theorem infinite_reading_support (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p)
    (L k D v7 B : ℝ) (hB : 0 < B) (hv7 : 0 < v7) (C : Finset ι → ℝ) (I7 : Finset ι)
    (hsource : ∀ x, 0 ≤ x → ∀ b : Bool, InfiniteSupport r L k D x 1 (signValue b) C (prefixAmplitude I7 [])
      ((13/1000:ℝ)*Real.exp (-x)))
    (hcap : ∀ (x : ℝ) (a : ι → ℝ), (∀ p, a p ≤ 1) → InfiniteSupport r L k D x 1 (-1) C a (1002/1000))
    (I : List ι) (hI : I.Nodup) (hdis : ∀ p ∈ I, p ∉ I7) (hclock : ClockOK r v7 B I)
    (x : ℝ) (hx : 0 ≤ x) (b : Bool) (hstart : b=true ∨ 1 ≤ physicalScale r v7 B I x) :
    InfiniteSupport r L k D x 1 (signValue b) C (prefixAmplitude I7 I)
      ((1002/1000:ℝ)*gamma r I*directReading r v7 B I x b) := by
  have hr' : ∀ p, 0 < r p := fun p => lt_of_lt_of_le zero_lt_one (hr p)
  induction I generalizing x b with
  | nil =>
    intro S hS R lam hlam
    have hsrc := hsource x hx b S hS R lam hlam
    have hb0 : (1002/1000:ℝ)*baseReading x = (13/1000:ℝ)*Real.exp (-x) := by unfold baseReading; ring
    cases b
    · simp only [gamma,directReading,Bool.false_eq_true,ite_false,mul_one,hb0]
      exact hsrc
    · simp only [gamma,directReading,ite_true,mul_one]
      by_cases hmin : 1 ≤ baseReading x
      · rw [min_eq_left hmin,mul_one]
        exact hcap x _ (prefixAmplitude_le_one I7 []) S hS R lam hlam
      · rw [min_eq_right (le_of_not_ge hmin),hb0]
        exact hsrc
  | cons p I ih =>
    have hp := (List.nodup_cons.mp hI).1
    have htail := (List.nodup_cons.mp hI).2
    have hdis' : ∀ q ∈ I, q ∉ I7 := fun q h => hdis q (List.mem_cons_of_mem _ h)
    have hclock' := hclock.tail r v7 B p I
    have hclockp := hclock p [] I rfl
    have hgamma := gamma_ge_one r hr (p::I)
    intro S hS R lam hlam
    have hcap' : -centered r S (observable r C R lam) ≤ 1002/1000 := by
      have h := hcap x _ (prefixAmplitude_le_one I7 (p::I)) S hS R lam hlam
      simpa using h
    by_cases hnegsmall : b=true ∧ physicalScale r v7 B (p::I) x < 2
    · rw [hnegsmall.1]
      simp only [signValue,ite_true,neg_mul,one_mul,directReading,if_pos hnegsmall.2,mul_one]
      linarith only [hcap',mul_le_mul_of_nonneg_left hgamma (by norm_num : (0:ℝ) ≤ 1002/1000)]
    · have hstart' : SpectralChen.Resolvent.x (start b) ≤ physicalScale r v7 B (p::I) x := by
        cases b
        · simpa [SpectralChen.Resolvent.x,start] using hstart
        · norm_num [SpectralChen.Resolvent.x,start]
          exact le_of_not_gt (fun h => hnegsmall ⟨rfl,h⟩)
      have hspos : 0 < physicalScale r v7 B (p::I) x := by
        cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hstart' <;> linarith
      have ht := directScale_step r hr' hv7 hB p I hspos
      have hshift := shiftedScale r (x := x) hB p I hclockp
      have hshiftpos : 0 < physicalScale r v7 B I (x-Real.log (r p+2)) := by
        cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hstart' <;> linarith
      have hxd : 0 ≤ x-Real.log (r p+2) := by
        have hd := dimension_pos r hr' hv7 I
        unfold physicalScale at hshiftpos
        exact (pos_of_mul_pos_left ((div_pos_iff_of_pos_right hB).mp hshiftpos) hd.le).le
      have hstart1 : b=true ∨ 1 ≤ physicalScale r v7 B I x := by
        cases b
        · right; norm_num [SpectralChen.Resolvent.x,start] at hstart'; linarith
        · exact Or.inl rfl
      have hstart2 : (!b)=true ∨ 1 ≤ physicalScale r v7 B I (x-Real.log (r p+2)) := by
        cases b
        · exact Or.inl rfl
        · right; norm_num [SpectralChen.Resolvent.x,start] at hstart'; linarith
      have hbase := ih htail hdis' hclock' x hx b hstart1
      have hopp := ih htail hdis' hclock' _ hxd (!b) hstart2
      have hatt : attenuation r p (primeU r p) (Real.log (r p+2)) ≤ 1 :=
        (attenuation_lt_one r p (hr' p) (primeU_lt_one r p (hr p)) le_rfl).le
      have hattpos := attenuation_pos r p (hr' p) (d := Real.log (r p+2)) (primeU_pos r p (hr p)).le
      have hopp' : InfiniteSupport r L k D (x-Real.log (r p+2))
          (1*attenuation r p (primeU r p) (Real.log (r p+2))) (-signValue b) C (prefixAmplitude I7 I)
          ((1002/1000:ℝ)*gamma r I*directReading r v7 B I (x-Real.log (r p+2)) (!b)) := by
        intro T hT R' lam' hlam'
        rw [← signValue_flip]
        exact hopp T (infinite_feasible_mono_beta _ _ _ _ _ _ _ (by positivity) (by simpa using hatt) T hT) R' lam' hlam'
      have hstep := infinite_singleton r L k D x 1 (signValue b) C (prefixAmplitude I7 I) p
        (hr' p) (primeU_pos r p (hr p)) (primeU_lt_one r p (hr p)) (by norm_num)
        (prefixAmplitude_nonneg I7 I) (δ := 1) (by norm_num) le_rfl hx hxd
        (by positivity [directReading_nonneg r hr' v7 B I x b, gamma_ge_one r hr I])
        (by positivity [directReading_nonneg r hr' v7 B I (x-Real.log (r p+2)) (!b), gamma_ge_one r hr I]) hbase hopp'
      rw [← prefixAmplitude_insert I7 I p (hdis p List.mem_cons_self) hp] at hstep
      have hsp := hstep S hS R lam hlam
      have hnum := infinite_normalized_update r p (hr p) I (by linarith [gamma_ge_one r hr I])
        (directReading_nonneg r hr' v7 B I x b) (directReading_nonneg r hr' v7 B I (x-Real.log (r p+2)) (!b))
      have hnum' : signValue b*centered r S (observable r C R lam) ≤
          (1002/1000:ℝ)*gamma r (p::I)*((directReading r v7 B I x b+primeG r p*directReading r v7 B I (x-Real.log (r p+2)) (!b))/weight r p false) := by
        linarith only [hsp,hnum]
      cases b
      · simpa [directReading] using hnum'
      · have hs2 : ¬ physicalScale r v7 B (p::I) x < 2 := fun h => hnegsmall ⟨rfl,h⟩
        simp only [directReading,ite_true,if_neg hs2]
        let q := (directReading r v7 B I x true+primeG r p*directReading r v7 B I (x-Real.log (r p+2)) (!true))/weight r p false
        change _ ≤ (1002/1000:ℝ)*gamma r (p::I)*min 1 q
        by_cases hq : 1 ≤ q
        · rw [min_eq_left hq]
          simp only [mul_one,signValue,ite_true,neg_mul,one_mul]
          linarith only [hcap',mul_le_mul_of_nonneg_left hgamma (by norm_num : (0:ℝ) ≤ 1002/1000)]
        · rw [min_eq_right (le_of_not_ge hq)]
          exact hnum'

end
end Second.Flow
