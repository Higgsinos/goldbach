import SpectralChen.Transfer.GlobalResolventData

/-! Extraction of the integral inequalities from finite signed observations.
A state records (scale, normalized error). Changing to the previous
coordinate strictly increases the scale. The shifted state can have a
scale below 1 and then only its one-sided cap will be used. -/
noncomputable section
namespace SpectralChen.Resolvent
open MeasureTheory Real Set

abbrev States := Finset (ℝ × ℝ)

def signed (b : Bool) (e : ℝ) := if b then -e else e

def values (S : States) (b : Bool) (s : ℝ) : Finset ℝ :=
  insert 0 ((S.filter fun p => s ≤ p.1).image fun p => signed b p.2)

def envelope (S : States) (b : Bool) (s : ℝ) : ℝ :=
  (values S b s).sup' ⟨0, Finset.mem_insert_self _ _⟩ id

variable {S : States} {b : Bool} {s t e y : ℝ}

theorem envelope_nonneg (S : States) (b : Bool) (s : ℝ) : 0 ≤ envelope S b s :=
  Finset.le_sup' id (Finset.mem_insert_self _ _)

theorem le_envelope (he : (t,e) ∈ S) (hs : s ≤ t) :
    signed b e ≤ envelope S b s := by
  apply Finset.le_sup' (b := signed b e) id
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(t,e),Finset.mem_filter.mpr ⟨he,hs⟩,rfl⟩)

theorem envelope_le (hy : 0 ≤ y)
    (h : ∀ t e, (t,e) ∈ S → s ≤ t → signed b e ≤ y) : envelope S b s ≤ y := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hy
  obtain ⟨⟨t,e⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
  exact h t e hp ht

theorem envelope_decreasing (S : States) (b : Bool) : Antitone (envelope S b) := by
  intro s t hst
  exact envelope_le (envelope_nonneg _ _ _) fun _ _ he ht => le_envelope he (hst.trans ht)

theorem envelope_compact (S : States) : ∃ R : ℝ, ∀ b s, R ≤ s → envelope S b s = 0 := by
  obtain ⟨R,hR⟩ := (S.image Prod.fst).bddAbove
  refine ⟨R+1,fun b s hs => le_antisymm (envelope_le le_rfl ?_) (envelope_nonneg _ _ _)⟩
  intro t e he hst
  have ht : t ≤ R := hR (Finset.mem_image.mpr ⟨(t,e),he,rfl⟩)
  linarith

theorem envelope_integrable (S : States) (b : Bool) (s : ℝ) :
    IntegrableOn (envelope S b) (Ioi s) := by
  obtain ⟨R,hR⟩ := envelope_compact S
  have h₁ : IntegrableOn (envelope S b) (Icc s R) :=
    AntitoneOn.integrableOn_isCompact isCompact_Icc ((envelope_decreasing S b).antitoneOn _)
  have h₂ : IntegrableOn (envelope S b) (Ioi R) :=
    integrableOn_zero.congr_fun (fun t ht => (hR b t (le_of_lt ht)).symm) measurableSet_Ioi
  apply (h₁.union h₂).mono_set
  intro t ht
  rcases le_or_gt t R with h | h
  · exact Or.inl ⟨le_of_lt ht,h⟩
  · exact Or.inr h

/-- One for the part below the cutoff, followed by the shifted tail. -/
def remaining (S : States) (b : Bool) (l s : ℝ) : ℝ :=
  max (l-s) 0 + tail (envelope S b) (max l s - 1)

theorem remaining_nonneg (S : States) (b : Bool) (l s : ℝ) :
    0 ≤ remaining S b l s :=
  add_nonneg (le_max_right _ _) (setIntegral_nonneg measurableSet_Ioi
    (fun _ _ => envelope_nonneg _ _ _))

/-- A coordinate that straddles the cutoff uses both estimates on their
own subintervals. This comparison is also valid for a negative child. -/
theorem remaining_step {l c : ℝ} (hst : s ≤ t)
    (hcap : s < l → c ≤ 1) (hshift : l ≤ t → c ≤ envelope S b (t-1)) :
    remaining S b l t + (t-s)*c ≤ remaining S b l s := by
  unfold remaining
  rcases lt_or_ge t l with ht | ht
  · rw [max_eq_left ht.le, max_eq_left (hst.trans ht.le),
      max_eq_left (sub_nonneg.mpr ht.le), max_eq_left (sub_nonneg.mpr (hst.trans ht.le))]
    linarith only [mul_le_mul_of_nonneg_left (hcap (hst.trans_lt ht)) (sub_nonneg.mpr hst)]
  have hlt : max l s - 1 ≤ t - 1 := sub_le_sub (max_le ht hst) le_rfl
  have hf := envelope_integrable S b (max l s - 1)
  have hg := hf.mono_set (show Ioc (max l s - 1) (t - 1) ⊆ Ioi (max l s - 1) from
    fun _ hx => hx.1)
  have hpart := setIntegral_mono_on
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne) hg measurableSet_Ioc
    (fun u hu => (hshift ht).trans (envelope_decreasing S b hu.2))
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlt),smul_eq_mul] at hpart
  have hu : Ioc (max l s - 1) (t-1) ∪ Ioi (t-1) = Ioi (max l s - 1) := by
    rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left hlt]
  rw [max_eq_right ht, max_eq_right (sub_nonpos.mpr ht)]
  unfold tail
  rw [← hu,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg
    (hf.mono_set (Ioi_subset_Ioi hlt))]
  rcases lt_or_ge s l with hs | hs
  · rw [max_eq_left hs.le] at *
    rw [max_eq_left (sub_nonneg.mpr hs.le)]
    linarith only [hpart, mul_le_mul_of_nonneg_left (hcap hs) (sub_nonneg.mpr hs.le)]
  · rw [max_eq_right hs] at *
    rw [max_eq_right (sub_nonpos.mpr hs)]
    linarith only [hpart]

def cutoff (b : Bool) : ℝ := if b then 2 else 3

def base (s : ℝ) : ℝ := 0.01 * exp (-2*s)

def budget (S : States) (b : Bool) (s : ℝ) : ℝ :=
  s * base s + remaining S (!b) (cutoff b) s

theorem base_weight (hs : 1 ≤ s) (hst : s ≤ t) : t * base t ≤ s * base s := by
  have h : t ≤ s * exp (-2*s - (-2*t)) := by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-2*s - (-2*t)))
      (show 0 ≤ s by linarith)
    nlinarith only [h1,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hst),hst]
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)] at h
  unfold base
  linarith only [h]

/-- The base case is the first seven coordinates. At every other
coordinate t is the scale before the update and u is the altered scale.
The inactive update is covered by c=0 and ρ=0. -/
def LocalSteps (S : States) : Prop :=
  ∀ s e, (s,e) ∈ S → 1 ≤ s →
    |e| ≤ base s ∨
      ∃ t a u c ρ : ℝ, (t,a) ∈ S ∧ s < t ∧ t-1 ≤ u ∧
        (c = 0 ∨ (u,c) ∈ S) ∧ -c ≤ 1 ∧ 0 ≤ ρ ∧
        (1+ρ)*(s*e) = t*a - (t-s)*c

private theorem cost_step (hs : x (start b) ≤ s) (hst : s ≤ t)
    {u c : ℝ} (hu : t-1 ≤ u) (hc : c = 0 ∨ (u,c) ∈ S) (hcap : -c ≤ 1) :
    budget S b t + (t-s)*signed (!b) c ≤ budget S b s := by
  have hbase : 1 ≤ s := by cases b <;> norm_num [x,start] at hs <;> linarith
  have h1 : s < cutoff b → signed (!b) c ≤ 1 := by
    cases b <;> norm_num [signed,cutoff,x,start] at * <;> intros <;> linarith
  have h2 : cutoff b ≤ t → signed (!b) c ≤ envelope S (!b) (t-1) := by
    intro _
    rcases hc with rfl | hc
    · simpa [signed] using envelope_nonneg S (!b) (t-1)
    · exact le_envelope hc hu
  unfold budget
  rw [add_assoc]
  exact add_le_add (base_weight hbase hst) (remaining_step hst h1 h2)

theorem LocalSteps.weighted (h : LocalSteps S) (he : (s,e) ∈ S)
    (hs : x (start b) ≤ s) : s * signed b e ≤ budget S b s := by
  classical
  let bad := S.filter fun p => x (start b) ≤ p.1 ∧ budget S b p.1 < p.1 * signed b p.2
  by_contra! hbad
  obtain ⟨⟨v,w⟩,hp,hm⟩ := bad.exists_max_image Prod.fst
    ⟨(s,e),Finset.mem_filter.mpr ⟨he,hs,hbad⟩⟩
  obtain ⟨hp,hv,hw⟩ := Finset.mem_filter.mp hp
  change x (start b) ≤ v at hv
  change budget S b v < v * signed b w at hw
  have hv1 : 1 ≤ v := by cases b <;> norm_num [x,start] at hv <;> linarith
  have hv0 : 0 ≤ v := by linarith
  have hrem := remaining_nonneg S (!b) (cutoff b) v
  rcases h v w hp hv1 with hw' | ⟨t,a,u,c,ρ,ha,ht,hu,hc,hcap,hρ,heq⟩
  · have hy : signed b w ≤ base v := by
      cases b <;> simp [signed] <;> linarith [abs_le.mp hw']
    exact (not_le.mpr hw) ((mul_le_mul_of_nonneg_left hy hv0).trans
      (le_add_of_nonneg_right hrem))
  have hold : t * signed b a ≤ budget S b t := by
    by_contra! hno
    exact (not_le.mpr ht) (hm (t,a) (Finset.mem_filter.mpr ⟨ha,hv.trans ht.le,hno⟩))
  have hpos : 0 ≤ v * signed b w :=
    le_trans (add_nonneg (mul_nonneg hv0 (show 0 ≤ base v by unfold base; positivity)) hrem) hw.le
  have hsign : (1+ρ)*(v*signed b w) = t*signed b a + (t-v)*signed (!b) c := by
    cases b <;> simp [signed] <;> linarith only [heq]
  have hcst := cost_step hv ht.le hu hc hcap
  linarith only [hw,hold,hsign,hcst,mul_nonneg hρ hpos]


theorem LocalSteps.envelope_bound (h : LocalSteps S) (hs : x (start b) ≤ s) :
    envelope S b s ≤ base s + remaining S (!b) (cutoff b) s / s := by
  have hs0 : 0 < s := by cases b <;> norm_num [x,start] at hs <;> linarith
  have hrem := remaining_nonneg S (!b) (cutoff b) s
  have hb : 0 ≤ base s := by unfold base; positivity
  apply envelope_le (add_nonneg hb (div_nonneg hrem hs0.le))
  intro t e he hst
  have hm : budget S b t ≤ budget S b s := by
    have hm' := cost_step (S := S) hs hst (u := t-1) le_rfl (c := 0) (Or.inl rfl)
      (by norm_num)
    simpa [signed] using hm'
  have hw := (h.weighted he (hs.trans hst)).trans hm
  rw [← mul_div_cancel_right₀ (base s) hs0.ne',← add_div,le_div_iff₀ hs0]
  by_cases hy : 0 ≤ signed b e
  · unfold budget at hw
    linarith only [hw,mul_le_mul_of_nonneg_left hst hy]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hs0.le)
      (add_nonneg (mul_nonneg hb hs0.le) hrem)

/-- Both continuous inequalities now follow from the local observations. -/
theorem LocalSteps.readings (h : LocalSteps S) : Readings (envelope S) where
  decreasing := fun b => (envelope_decreasing S b).antitoneOn _
  integrable := fun b => envelope_integrable S b _
  compact := envelope_compact S
  pos := by
    intro s hs
    have hx : x (start false) ≤ s := by norm_num [x,start]; exact hs
    have he : max 3 s - 1 = max 2 (s-1) := by
      rcases le_total s 3 with h | h
      · rw [max_eq_left h,max_eq_left (by linarith)]
        norm_num
      · rw [max_eq_right h,max_eq_right (by linarith)]
    simpa [base,remaining,cutoff,he] using h.envelope_bound hx
  neg := by
    intro s hs
    have hx : x (start true) ≤ s := by norm_num [x,start]; exact hs
    simpa [base,remaining,cutoff,max_eq_right hs,max_eq_right (sub_nonpos.mpr hs)]
      using h.envelope_bound hx

theorem LocalSteps.at_grid (h : LocalSteps S) (he : (s,e) ∈ S)
    {i : ℕ} (hi : start b ≤ i) (hi' : i ≤ 180) (hs : x i ≤ s) :
    signed b e ≤ (points b i : ℝ) / 1000000000 :=
  (le_envelope he le_rfl).trans (h.readings.at_grid hi hi' hs)

/-- A state in the paper's original coordinates. T is the remaining
logarithmic budget and v is the product of the reference miss factors. -/
def state (key T v E : ℝ) : ℝ × ℝ :=
  (T / (key / v), E / (1.005 * v))

/-- The three arithmetic inputs are the base error on seven coordinates,
the upper bound on log p at the previous scale, and the lattice lower
bound on the altered reading. For an inactive coordinate take ρ=C=0. -/
def Coordinates (key : ℝ) (S : States) : Prop := 0 < key ∧
  ∀ s e, (s,e) ∈ S → 1 ≤ s →
    |e| ≤ base s ∨
    ∃ T v g ρ p E A C : ℝ, 0 < v ∧ 0 < g ∧ g < 1 ∧ 0 ≤ ρ ∧
      (s,e) = state key T ((1-g)*v) E ∧ state key T v A ∈ S ∧
      (C = 0 ∨ state key (T-log p) v C ∈ S) ∧
      log p ≤ key / v ∧ -C ≤ 1.005*v ∧ (1+ρ)*E = A - g*C

theorem Coordinates.localSteps {key : ℝ} (h : Coordinates key S) : LocalSteps S := by
  intro s e he hs
  have hk := h.1
  rcases h.2 s e he hs with hb |
    ⟨T,v,g,ρ,p,E,A,C,hv,hg,hg',hρ,hstate,hA,hC,hlog,hcap,heq⟩
  · exact Or.inl hb
  right
  unfold state at *
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hstate
  have hV : 0 < 1-g := sub_pos.mpr hg'
  have hv' : 0 < key / v := by positivity
  have hT := (div_pos_iff_of_pos_right (by positivity : 0 < key / ((1-g)*v))).mp
    (lt_of_lt_of_le zero_lt_one hs)
  refine ⟨T / (key / v), A / (1.005 * v), (T-log p) / (key / v), C / (1.005 * v),
    ρ, hA, ?_, ?_, ?_, ?_, hρ, ?_⟩
  · apply div_lt_div_of_pos_left hT hv'
    apply div_lt_div_of_pos_left hk (by positivity)
    nlinarith only [mul_pos hg hv]
  · rw [sub_div]
    exact sub_le_sub_left ((div_le_one hv').mpr hlog) _
  · exact hC.imp (fun h0 => by rw [h0,zero_div]) id
  · rw [←neg_div]
    exact (div_le_one (by positivity)).mpr hcap
  · field_simp
    linarith only [heq]

theorem Coordinates.readings {key : ℝ} (h : Coordinates key S) : Readings (envelope S) :=
  h.localSteps.readings

end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.LocalSteps.at_grid
#print axioms SpectralChen.Resolvent.Coordinates.readings
