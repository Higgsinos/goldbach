import Second.Flow.Halfline

namespace Second.Flow

open SpectralChen.Resolvent
open Real
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def primeG (r : ι → ℝ) (p : ι) : ℝ := 1/(r p+1)

def primeU (r : ι → ℝ) (p : ι) : ℝ := 1-1/(100*(r p+2)^2)

def dimension (r : ι → ℝ) (v7 : ℝ) : List ι → ℝ
  | [] => v7
  | p::I => weight r p false * dimension r v7 I

def gamma (r : ι → ℝ) : List ι → ℝ
  | [] => 1
  | p::I => (primeU r p)⁻¹*gamma r I

def physicalScale (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) : ℝ := x*dimension r v7 I/B

def baseReading (x : ℝ) : ℝ := (13/1000:ℝ)*Real.exp (-x)/(1002/1000)

/-- The normalized directed prices obtained from I4, with the negative cap
available below its comparison threshold. -/
def directReading (r : ι → ℝ) (v7 B : ℝ) : List ι → ℝ → Bool → ℝ
  | [], x, b => if b then min 1 (baseReading x) else baseReading x
  | p::I,x,b =>
    let q := (directReading r v7 B I x b + primeG r p*directReading r v7 B I (x-Real.log (r p+2)) (!b))/weight r p false
    if b then if physicalScale r v7 B (p::I) x < 2 then 1 else min 1 q else q

lemma weight_false_identity (r : ι → ℝ) (p : ι) (hr : 0 < r p) : weight r p false = 1-primeG r p := by
  simp only [weight, Bool.false_eq_true, ite_false, primeG]
  field_simp
  ring

lemma dimension_pos (r : ι → ℝ) (hr : ∀ p, 0 < r p) {v7 : ℝ} (hv : 0 < v7) (I : List ι) :
    0 < dimension r v7 I := by
  induction I with
  | nil => exact hv
  | cons p I ih => exact mul_pos (local_weight_pos r p (hr p) false) ih

lemma directReading_nonneg (r : ι → ℝ) (hr : ∀ p, 0 < r p) (v7 B : ℝ) (I : List ι) (x : ℝ) (b : Bool) :
    0 ≤ directReading r v7 B I x b := by
  induction I generalizing x b with
  | nil => cases b <;> simp [directReading,baseReading] <;> positivity
  | cons p I ih =>
    have h : 0 ≤ (directReading r v7 B I x b+primeG r p*directReading r v7 B I (x-Real.log (r p+2)) (!b))/weight r p false := by
      apply div_nonneg
      · exact add_nonneg (ih x b) (mul_nonneg (by unfold primeG; have := hr p; positivity) (ih _ _))
      · exact (local_weight_pos r p (hr p) false).le
    cases b
    · simpa [directReading] using h
    · simp only [directReading,ite_true]; split; norm_num; exact le_min zero_le_one h

lemma directReading_cap (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) : directReading r v7 B I x true ≤ 1 := by
  cases I
  · simp [directReading]
  · simp only [directReading,ite_true]
    split
    · norm_num
    · exact min_le_left _ _

lemma baseReading_small {x v7 B : ℝ} (hB : 0 < B) (hv7 : 0 < v7) (hkey : 324/100*v7 ≤ B)
    (hs : 1 ≤ x*v7/B) : baseReading x ≤ base (x*v7/B) := by
  let s := x*v7/B
  have hs' : 1 ≤ s := hs
  have hs0 : 0 ≤ s := by linarith
  have hx : x = s*(B/v7) := by unfold s; field_simp
  have hxs : 324/100*s ≤ x := by
    rw [hx]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hv7).2 hkey) hs0 |>.trans_eq (by ring)
  have hE : (13/10:ℝ) ≤ Real.exp (x-2*s) := by
    have h := Real.add_one_le_exp (x-2*s)
    linarith
  have hExp : Real.exp (-x)*(13/10) ≤ Real.exp (-2*s) := by
    have h := mul_le_mul_of_nonneg_left hE (Real.exp_pos (-x)).le
    rwa [← Real.exp_add,show -x+(x-2*s) = -2*s by ring] at h
  unfold baseReading base
  linarith [Real.exp_pos (-x)]

lemma directReading_source (r : ι → ℝ) {v7 B x : ℝ} (hB : 0 < B) (hv7 : 0 < v7)
    (hkey : 324/100*v7 ≤ B) (b : Bool) (hs : 1 ≤ physicalScale r v7 B [] x) :
    directReading r v7 B [] x b ≤ base (physicalScale r v7 B [] x) := by
  have h := baseReading_small hB hv7 hkey hs
  cases b <;> simp only [directReading,physicalScale,dimension,ite_true,Bool.false_eq_true,ite_false]
  · exact h
  · exact (min_le_right _ _).trans h

lemma directReading_step (r : ι → ℝ) (hr : ∀ p, 0 < r p) {v7 B x : ℝ} (hB : 0 < B) (hv7 : 0 < v7)
    (p : ι) (I : List ι) (b : Bool) (hs : SpectralChen.Resolvent.x (start b) ≤ physicalScale r v7 B (p::I) x) :
    physicalScale r v7 B (p::I) x * directReading r v7 B (p::I) x b ≤
      physicalScale r v7 B I x * directReading r v7 B I x b +
      (physicalScale r v7 B I x-physicalScale r v7 B (p::I) x)*
        directReading r v7 B I (x-Real.log (r p+2)) (!b) := by
  let s := physicalScale r v7 B (p::I) x
  let t := physicalScale r v7 B I x
  let a := directReading r v7 B I x b
  let c := directReading r v7 B I (x-Real.log (r p+2)) (!b)
  have hs0 : 0 ≤ s := by cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hs <;> linarith
  have hW : 0 < weight r p false := local_weight_pos r p (hr p) false
  have hq : directReading r v7 B (p::I) x b ≤ (a+primeG r p*c)/weight r p false := by
    cases b
    · rfl
    · have h2 : 2 ≤ s := by norm_num [SpectralChen.Resolvent.x,start] at hs; exact hs
      simp only [directReading,ite_true]
      rw [if_neg (show ¬ physicalScale r v7 B (p::I) x < 2 from not_lt.mpr h2)]
      exact min_le_right _ _
  have hst : s = weight r p false*t := by simp only [s,t,physicalScale,dimension]; ring
  have hprod : t-s = primeG r p*t := by rw [hst,weight_false_identity r p (hr p)]; ring
  calc
    _ ≤ s*((a+primeG r p*c)/weight r p false) := mul_le_mul_of_nonneg_left hq hs0
    _ = t*a+(t-s)*c := by rw [hprod,hst]; field_simp

lemma directScale_step (r : ι → ℝ) (hr : ∀ p, 0 < r p) {v7 B x : ℝ}
    (hv7 : 0 < v7) (hB : 0 < B) (p : ι) (I : List ι)
    (hs : 0 < physicalScale r v7 B (p::I) x) :
    physicalScale r v7 B (p::I) x < physicalScale r v7 B I x := by
  have hV := dimension_pos r hr hv7 I
  have hW : 0 < weight r p false := local_weight_pos r p (hr p) false
  have hx : 0 < x := by
    by_contra! hx
    have h : physicalScale r v7 B (p::I) x ≤ 0 := by
      unfold physicalScale
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx (dimension_pos r hr hv7 (p::I)).le) hB.le
    linarith
  have ht : 0 < physicalScale r v7 B I x := by unfold physicalScale; positivity
  have hgt : 0 < primeG r p := by unfold primeG; have := hr p; positivity
  have h1 : physicalScale r v7 B (p::I) x = (1-primeG r p)*physicalScale r v7 B I x := by
    simp only [physicalScale,dimension]
    rw [weight_false_identity r p (hr p)]
    ring
  rw [h1]
  nlinarith only [mul_pos hgt ht]

lemma shiftedScale (r : ι → ℝ) {v7 B x : ℝ} (hB : 0 < B) (p : ι) (I : List ι)
    (hclock : Real.log (r p+2)*dimension r v7 I ≤ B) :
    physicalScale r v7 B I x-1 ≤ physicalScale r v7 B I (x-Real.log (r p+2)) := by
  have h := (div_le_one hB).mpr hclock
  unfold physicalScale
  rw [sub_mul,sub_div]
  linarith


def readingNode (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) (b : Bool) : ℝ×ℝ :=
  (physicalScale r v7 B I x, if b then -directReading r v7 B I x b else directReading r v7 B I x b)

lemma readingNode_signed (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) (b : Bool) :
    signed b (readingNode r v7 B I x b).2 = directReading r v7 B I x b := by
  cases b <;> simp [signed,readingNode]

lemma readingNode_flip (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) (b : Bool) :
    signed (!b) (readingNode r v7 B I x b).2 = -directReading r v7 B I x b := by
  cases b <;> simp [signed,readingNode]

def readingPair (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) : States :=
  Finset.univ.image (readingNode r v7 B I x)

def readingTree (r : ι → ℝ) (v7 B : ℝ) : List ι → ℝ → States
  | [], x => readingPair r v7 B [] x
  | p::I, x => readingPair r v7 B (p::I) x ∪ (readingTree r v7 B I x ∪ readingTree r v7 B I (x-Real.log (r p+2)))

lemma readingNode_mem (r : ι → ℝ) (v7 B : ℝ) (I : List ι) (x : ℝ) (b : Bool) :
    readingNode r v7 B I x b ∈ readingTree r v7 B I x := by
  have h : readingNode r v7 B I x b ∈ readingPair r v7 B I x := Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
  cases I
  · exact h
  · exact Finset.mem_union_left _ h

lemma readingNode_cap (r : ι → ℝ) (hr : ∀ p, 0 < r p) (v7 B : ℝ) (I : List ι) (x : ℝ) (b : Bool) :
    -(readingNode r v7 B I x b).2 ≤ 1 := by
  cases b
  · simp only [readingNode,Bool.false_eq_true,ite_false]
    linarith [directReading_nonneg r hr v7 B I x false]
  · simp only [readingNode,ite_true,neg_neg]
    exact directReading_cap r v7 B I x

def ClockOK (r : ι → ℝ) (v7 B : ℝ) (I : List ι) : Prop :=
  ∀ p J K, I = J++p::K → Real.log (r p+2)*dimension r v7 K ≤ B

lemma ClockOK.tail (r : ι → ℝ) (v7 B : ℝ) (p : ι) (I : List ι) (h : ClockOK r v7 B (p::I)) : ClockOK r v7 B I := by
  intro q J K he
  exact h q (p::J) K (by simp [he])

lemma tree_direct (r : ι → ℝ) (hr : ∀ p, 0 < r p) {v7 B : ℝ} (hB : 0 < B) (hv7 : 0 < v7)
    (hkey : 324/100*v7 ≤ B) (I : List ι) (hclock : ClockOK r v7 B I) (x : ℝ) :
    DirectSteps (readingTree r v7 B I x) := by
  classical
  induction I generalizing x with
  | nil =>
    intro b s e hmem hs
    change (s,e) ∈ readingPair r v7 B [] x at hmem
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hmem
    have hscale : physicalScale r v7 B [] x = s := congrArg Prod.fst hc
    have hvalue : (readingNode r v7 B [] x c).2 = e := congrArg Prod.snd hc
    left
    by_cases hb : b=c
    · subst c
      rw [←hvalue,readingNode_signed,←hscale]
      exact directReading_source r hB hv7 hkey b (by cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hs <;> linarith)
    · have hflip : b = !c := by cases b <;> cases c <;> simp_all
      rw [hflip,←hvalue,readingNode_flip]
      have hn := directReading_nonneg r hr v7 B [] x c
      exact (neg_nonpos.mpr hn).trans (by unfold base; positivity)
  | cons p I ih =>
    intro b s e hmem hs
    have htail := hclock.tail r v7 B p I
    have hclockp := hclock p [] I rfl
    change (s,e) ∈ readingPair r v7 B (p::I) x ∪
      (readingTree r v7 B I x ∪ readingTree r v7 B I (x-Real.log (r p+2))) at hmem
    rcases Finset.mem_union.mp hmem with hroot|hchildren
    · obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hroot
      have hscale : physicalScale r v7 B (p::I) x = s := congrArg Prod.fst hc
      have hvalue : (readingNode r v7 B (p::I) x c).2 = e := congrArg Prod.snd hc
      by_cases hb : b=c
      · subst c
        right
        let a := readingNode r v7 B I x b
        let c := readingNode r v7 B I (x-Real.log (r p+2)) (!b)
        refine ⟨a.1,a.2,c.1,c.2,?_,?_,?_,?_,?_,?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (readingNode_mem r v7 B I x b))
        · rw [←hscale]
          exact directScale_step r hr hv7 hB p I (by cases b <;> norm_num [SpectralChen.Resolvent.x,start] at hs <;> linarith)
        · exact shiftedScale r hB p I hclockp
        · right
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (readingNode_mem r v7 B I _ (!b)))
        · exact readingNode_cap r hr v7 B I _ (!b)
        · rw [←hscale,←hvalue,readingNode_signed]
          change _ ≤ physicalScale r v7 B I x * signed b (readingNode r v7 B I x b).2 +
            (physicalScale r v7 B I x-physicalScale r v7 B (p::I) x)*signed (!b) (readingNode r v7 B I (x-Real.log (r p+2)) (!b)).2
          rw [readingNode_signed,readingNode_signed]
          exact directReading_step r hr hB hv7 p I b (by rwa [hscale])
      · left
        have hflip : b = !c := by cases b <;> cases c <;> simp_all
        rw [hflip,←hvalue,readingNode_flip]
        exact (neg_nonpos.mpr (directReading_nonneg r hr v7 B (p::I) x c)).trans (by unfold base; positivity)
    · rcases Finset.mem_union.mp hchildren with hleft|hright
      · rcases ih htail x b s e hleft hs with hbase|⟨t,a,u,c,ha,ht,hu,hc,hcap,he⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨t,a,u,c,Finset.mem_union_right _ (Finset.mem_union_left _ ha),ht,hu,
            hc.imp id (fun h => Finset.mem_union_right _ (Finset.mem_union_left _ h)),hcap,he⟩
      · rcases ih htail _ b s e hright hs with hbase|⟨t,a,u,c,ha,ht,hu,hc,hcap,he⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨t,a,u,c,Finset.mem_union_right _ (Finset.mem_union_right _ ha),ht,hu,
            hc.imp id (fun h => Finset.mem_union_right _ (Finset.mem_union_right _ h)),hcap,he⟩

/-- The normalized recurrence obtains the independently certified half-line
point prices at all relevant grid indices. -/
lemma directReading_at_grid (r : ι → ℝ) (hr : ∀ p, 0 < r p) {v7 B : ℝ} (hB : 0 < B) (hv7 : 0 < v7)
    (hkey : 324/100*v7 ≤ B) (I : List ι) (hclock : ClockOK r v7 B I) (x : ℝ)
    (b : Bool) (i : ℕ) (hi : start b ≤ i) (hi' : i ≤ 180)
    (hs : SpectralChen.Resolvent.x i ≤ physicalScale r v7 B I x) :
    directReading r v7 B I x b ≤ (points b i:ℝ)/1000000000 := by
  have h := (tree_direct r hr hB hv7 hkey I hclock x).at_grid (readingNode_mem r v7 B I x b) hi hi' hs
  change signed b (readingNode r v7 B I x b).2 ≤ _ at h
  rw [readingNode_signed] at h
  exact h

end
end Second.Flow
