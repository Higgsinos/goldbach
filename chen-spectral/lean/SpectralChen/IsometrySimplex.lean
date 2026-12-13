import SpectralChen.IsometryReflection

/-!
# Permutation symmetry of each simplex

The n-dimensional simplex is integrated in its first n coordinates. The last
coordinate is the remaining length. The integrands are nonnegative and may
have infinite integral. Regularity means measurability in each fixed list
length, expressed by substitution of any finite list of measurable functions.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Shape

inductive Coordinates {α : Type} [MeasurableSpace α] : (α → List ℝ) → Prop
  | nil : Coordinates (fun _ => [])
  | cons {x : α → ℝ} {L : α → List ℝ} (hx : Measurable x) (hL : Coordinates L) :
    Coordinates (fun a => x a :: L a)

def Regular (H : List ℝ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {L : α → List ℝ}, Coordinates L →
    Measurable fun a => H (L a)

def Symmetric (H : List ℝ → ℝ≥0∞) : Prop :=
  ∀ {l k : List ℝ}, l.Perm k → H l = H k

variable {H : List ℝ → ℝ≥0∞}

theorem Regular.cons (h : Regular H) (x : ℝ) : Regular (fun l => H (x::l)) :=
  fun {_} _ {_} hl => h (.cons measurable_const hl)

theorem Symmetric.cons (h : Symmetric H) (x : ℝ) : Symmetric (fun l => H (x::l)) :=
  fun hl => h (List.Perm.cons x hl)

/-- Lebesgue integration on the simplex of n+1 positive parts of total z.
The endpoint convention is immaterial. -/
def simplex : ℕ → ℝ → (List ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, z, H => H [z]
  | n+1, z, H => ∫⁻ x, simplex n (z-x) (fun l => H (x::l)) ∂seg z

theorem ae_interior (z : ℝ) : ∀ᵐ x ∂seg z, x ∈ Ioo 0 z := by
  rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem simplex_measurable (n : ℕ) {α : Type} [MeasurableSpace α]
    {z : α → ℝ} (hz : Measurable z) {F : α → List ℝ → ℝ≥0∞}
    (hf : ∀ {β : Type} [MeasurableSpace β] {g : β → α} {L : β → List ℝ},
      Measurable g → Coordinates L → Measurable fun b => F (g b) (L b)) :
    Measurable fun a => simplex n (z a) (F a) := by
  induction n generalizing α with
  | zero => exact hf measurable_id (.cons hz .nil)
  | succ n ih =>
    have hg : Measurable (fun p : α × ℝ =>
        simplex n (z p.1-p.2) (fun l => F p.1 (p.2::l))) := by
      refine ih (F := fun p l => F p.1 (p.2::l)) ((hz.comp measurable_fst).sub measurable_snd) ?_
      exact fun {_} _ {_} {_} hm hl =>
        hf (measurable_fst.comp hm) (.cons (measurable_snd.comp hm) hl)
    have hs : MeasurableSet {p : α × ℝ | p.2 ∈ Ioc 0 (z p.1)} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
        (measurableSet_le measurable_snd (hz.comp measurable_fst))
    have he (a : α) : simplex (n+1) (z a) (F a) =
        ∫⁻ x, (Ioc 0 (z a)).indicator
          (fun x => simplex n (z a-x) (fun l => F a (x::l))) x := by
      rw [lintegral_indicator measurableSet_Ioc]; rfl
    simp_rw [he]
    exact (hg.indicator hs).lintegral_prod_right'

theorem sections (n : ℕ) (z : ℝ) (h : Regular H) :
    Measurable fun x => simplex n (z-x) (fun l => H (x::l)) :=
  simplex_measurable n (F := fun x l => H (x::l)) (measurable_const.sub measurable_id)
    fun {_} _ {_} {_} hm hl => h (.cons hm hl)

theorem simplex_mul (n : ℕ) (s : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : List ℝ → ℝ≥0∞) :
    simplex n s (fun l => c * F l) = c * simplex n s F := by
  induction n generalizing s F with
  | zero => rfl
  | succ n ih =>
    rw [simplex, simplex]
    simp_rw [ih]
    rw [lintegral_const_mul' c _ hc]

private theorem triangle {s : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (h : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∫⁻ y, F x y ∂seg (s-x) ∂seg s) =
    ∫⁻ y, ∫⁻ x, F x y ∂seg (s-y) ∂seg s := by
  let G := fun x y => if x+y ≤ s then F x y else 0
  have hg : Measurable (Function.uncurry G) :=
    h.indicator (s := {p : ℝ × ℝ | p.1+p.2 ≤ s})
      (measurableSet_le (by fun_prop) measurable_const)
  calc
    _ = ∫⁻ x, ∫⁻ y, G x y ∂seg s ∂seg s := by
      apply lintegral_congr_ae
      filter_upwards [ae_interior s] with x hx
      have he : G x = (Iic (s-x)).indicator (F x) := by
        ext y; simp [G, Set.indicator, le_sub_iff_add_le']
      rw [he, lintegral_indicator measurableSet_Iic, seg, seg,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ hx.1.le)]
    _ = ∫⁻ y, ∫⁻ x, G x y ∂seg s ∂seg s := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_interior s] with y hy
      have he : (fun x => G x y) = (Iic (s-y)).indicator (fun x => F x y) := by
        ext x; simp [G, Set.indicator, le_sub_iff_add_le]
      rw [he, lintegral_indicator measurableSet_Iic, seg, seg,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ hy.1.le)]

def swapFirst : List ℝ → List ℝ
  | x::y::l => y::x::l
  | l => l

/-- Reflection swaps the final pair. All other adjacent exchanges come from
Fubini, including the correct treatment of the triangular boundary. -/
theorem simplex_swap (n : ℕ) (s : ℝ) (h : Regular H) :
    simplex (n+1) s H = simplex (n+1) s (fun l => H (swapFirst l)) := by
  cases n with
  | zero =>
    have hm : Measurable fun x => H [x,s-x] :=
      h (.cons measurable_id (.cons (measurable_const.sub measurable_id) .nil))
    simpa only [simplex, swapFirst, sub_sub_cancel] using
      ((reversing s).lintegral_comp hm).symm
  | succ n =>
    let F := fun x y => simplex n (s-x-y) (fun l => H (x::y::l))
    have hf : Measurable (Function.uncurry F) :=
      simplex_measurable n (F := fun p : ℝ × ℝ => fun l => H (p.1::p.2::l))
        ((measurable_const.sub measurable_fst).sub measurable_snd)
        fun {_} _ {_} {_} hm hl => h (.cons (measurable_fst.comp hm)
          (.cons (measurable_snd.comp hm) hl))
    refine (triangle (s := s) (F := F) hf).trans ?_
    rw [simplex]
    apply lintegral_congr
    intro y
    rw [simplex]
    apply lintegral_congr
    intro x
    unfold F
    rw [show s-x-y = s-y-x by ring]
    rfl

/-- The adjacent transposition at positions i and i+1, starting at zero. -/
def swapAt : ℕ → List ℝ → List ℝ
  | 0, l => swapFirst l
  | _+1, [] => []
  | i+1, x::l => x :: swapAt i l

theorem simplex_adjacent (n i : ℕ) (s : ℝ) (h : Regular H) :
    simplex n s H = simplex n s (fun l => H (swapAt i l)) := by
  induction n generalizing H s i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => exact simplex_swap n s h
    | succ i =>
      rw [simplex, simplex]
      exact lintegral_congr fun x => ih i (s-x) (h.cons x)

/-- Integrating the first coordinate against a symmetric density. -/
def firstMoment (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :=
  simplex n s (fun l => ENNReal.ofReal (l.headD 0) * H l)

theorem first_succ (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :
    firstMoment (n+1) s H =
      ∫⁻ x, ENNReal.ofReal x * simplex n (s-x) (fun l => H (x::l)) ∂seg s := by
  rw [firstMoment, simplex]
  exact lintegral_congr fun x => simplex_mul n (s-x) ENNReal.ofReal_ne_top
    (fun l => H (x::l))

private theorem first_descend (n : ℕ) (s : ℝ) (h : Regular H) (hs : Symmetric H) :
    firstMoment (n+1) s H =
      ∫⁻ x, firstMoment n (s-x) (fun l => H (x::l)) ∂seg s := by
  have hf : Regular (fun l => ENNReal.ofReal (l.headD 0) * H l) := by
    intro α _ L hl
    cases hl with
    | nil => exact measurable_const
    | cons hx hl => exact hx.ennreal_ofReal.mul (h (.cons hx hl))
  rw [firstMoment, simplex_swap n s hf, simplex]
  apply lintegral_congr
  intro x
  cases n with
  | zero =>
    rw [simplex, firstMoment, simplex, swapFirst, hs (List.Perm.swap x (s-x) [])]
    rfl
  | succ n =>
    rw [simplex, firstMoment, simplex]
    apply lintegral_congr
    intro y
    simp only [swapFirst, List.headD_cons, hs (List.Perm.swap x y _)]

theorem uniform_moment (n : ℕ) (s : ℝ) (h : Regular H) (hs : Symmetric H) :
    ENNReal.ofReal s * simplex n s H = ((n+1 : ℕ) : ℝ≥0∞) * firstMoment n s H := by
  induction n generalizing s H with
  | zero => simp [simplex, firstMoment]
  | succ n ih =>
    let B := fun x => simplex n (s-x) (fun l => H (x::l))
    have hB : Measurable B := sections n s h
    have he : ENNReal.ofReal s * simplex (n+1) s H =
        firstMoment (n+1) s H + ((n+1 : ℕ) : ℝ≥0∞) * firstMoment (n+1) s H := by
      conv_rhs => lhs; rw [first_succ]
      conv_rhs => rhs; rw [first_descend n s h hs]
      rw [simplex, ← lintegral_const_mul _ hB,
        ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
        ← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal x *
          simplex n (s-x) (fun l => H (x::l))) from measurable_id.ennreal_ofReal.mul hB)]
      apply lintegral_congr_ae
      filter_upwards [ae_interior s] with x hx
      rw [← ih (s-x) (h.cons x) (hs.cons x)]
      change ENNReal.ofReal s * B x =
        ENNReal.ofReal x * B x + ENNReal.ofReal (s-x) * B x
      rw [← add_mul, ← ENNReal.ofReal_add hx.1.le (sub_nonneg.mpr hx.2.le), add_sub_cancel]
    rw [he, Nat.cast_add (n+1) 1, Nat.cast_one, add_mul, one_mul, add_comm]

end SpectralChen.Shape
