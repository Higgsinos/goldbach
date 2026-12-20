import Second.Flow.Box
import Second.Flow.Polynomial
import Second.Flow.Comparison

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def InAmplitude (a lam : ι → ℝ) : Prop := ∀ p, 0 ≤ lam p ∧ lam p ≤ a p

/-- A directional price for the entire tensor and all its mixed derivatives. -/
def SupportBound (r : ι → ℝ) (H η c D x β σ : ℝ)
    (C : Finset ι → ℝ) (a : ι → ℝ) (E : ℝ) : Prop :=
  ∀ (S : State ι → ℝ), Feasible r H η c D x β S →
    ∀ (R : Finset ι) (lam : ι → ℝ), InAmplitude a lam →
      σ * centered r S (observable r C R lam) ≤ E

def influence (r : ι → ℝ) (u : ℝ) (w : ι → ℝ) (p : ι) : ℝ :=
  w p * ((r p)⁻¹ / u)

structure AdmissiblePath (r : ι → ℝ) (H η c D x β : ℝ) (a w : ι → ℝ) where
  density : State ι → ℝ
  mixed : Finset ι
  start : ι → ℝ
  speed : ι → ℝ
  feasible : Feasible r H η c D x β density
  startBound : InAmplitude a start
  speedBound : InAmplitude w speed

lemma line_in_amplitude {a w v z : ι → ℝ} (ha : InAmplitude a v) (hw : InAmplitude w z)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : InAmplitude (fun p => a p + w p) (line v z t) := by
  intro p
  have h1 := ha p
  have h2 := hw p
  have h3 : t*z p ≤ z p := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) h2.1]
  exact ⟨add_nonneg h1.1 (mul_nonneg ht.1 h2.1), by unfold line; linarith⟩

lemma influence_nonneg (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u : ℝ} (hu : 0 < u)
    (w : ι → ℝ) (hw : 0 ≤ w p) : 0 ≤ influence r u w p := by
  unfold influence
  positivity

lemma influence_mono (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u : ℝ} (hu : 0 < u)
    (w v : ι → ℝ) (hw : v p ≤ w p) : influence r u v p ≤ influence r u w p := by
  unfold influence
  exact mul_le_mul_of_nonneg_right hw (by positivity)

/-- Simultaneous evolution of the full primitive support bound, with the
weighted attenuation from all the tilted channel terms. -/
theorem support_affine_segment (r : ι → ℝ) (H η c D x β σ : ℝ) (C : Finset ι → ℝ)
    (a w : ι → ℝ) {u d m b α A B A' B' M : ℝ}
    (hr : ∀ p, 0 < r p) (hu : 0 < u) (hu' : u < 1) (hη : 0 ≤ η)
    (hβ : 0 < β) (ha : ∀ p, 0 ≤ a p) (hw : ∀ p, 0 ≤ w p)
    (hshift : ∀ p, 0 < w p → Real.log (r p + 2) ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hM : 0 ≤ M) (hα : Real.exp m - 1 ≤ α)
    (hmass : (∑ p, influence r u w p) ≤ m)
    (hweighted : (∑ p, influence r u w p * attenuation r p u d) ≤ m*b)
    (hinitial : SupportBound r H η c D x β σ C a (A+β*B))
    (huniform : SupportBound r H η c D x β σ C (fun p => a p+w p) M)
    (hopposite : ∀ p, 0 < w p → SupportBound r H η c D (x-d)
      (β * attenuation r p u d) (-σ) C (fun p => a p+w p)
      (A'+β*attenuation r p u d*B')) :
    SupportBound r H η c D x β σ C (fun p => a p+w p)
      ((A+α*(A+A')) + β*(B+α*(B+b*B'))) := by
  let κ := AdmissiblePath r H η c D x β a w
  let f := fun (k : κ) (t : ℝ) => σ * centered r k.density
    (observable r C k.mixed (line k.start k.speed t))
  let f' := fun (k : κ) (t : ℝ) => σ * ∑ p : ι, if p ∈ k.mixed then 0 else k.speed p *
    centered r k.density (fun s => eig r p (s p) * observable r C (insert p k.mixed)
      (line k.start k.speed t) s)
  have h0 : ∀ k : κ, f k 0 ≤ A+β*B := by
    intro k
    have he : line k.start k.speed 0 = k.start := by funext p; simp [line]
    change σ * centered r k.density (observable r C k.mixed (line k.start k.speed 0)) ≤ _
    rw [he]
    exact hinitial k.density k.feasible k.mixed k.start k.startBound
  have hbd : ∀ (k : κ) (t : ℝ), t ∈ Set.Icc 0 1 → f k t ≤ M := by
    intro k t ht
    exact huniform k.density k.feasible k.mixed _ (line_in_amplitude k.startBound k.speedBound ht)
  have hder : ∀ (k : κ) (t : ℝ), HasDerivAt (f k) (f' k t) t := by
    intro k t
    exact (centered_derivative r C k.mixed k.start k.speed k.density t).const_mul σ
  have hstep : ∀ (k : κ) (t : ℝ), t ∈ Set.Icc 0 1 → ∀ E : ℝ, 0 ≤ E →
      (∀ j : κ, f j t ≤ E) → f' k t ≤ m*(E+A'+β*b*B') := by
    intro k t ht E hE hf
    have hterm : ∀ p : ι, (σ * (if p ∈ k.mixed then 0 else k.speed p *
        centered r k.density (fun s => eig r p (s p) * observable r C (insert p k.mixed)
          (line k.start k.speed t) s))) ≤
          influence r u w p * (E+A'+β*attenuation r p u d*B') := by
      intro p
      have hwp := hw p
      have hrate := influence_nonneg r p (hr p) hu w hwp
      have hatt := (attenuation_pos r p (hr p) hu.le (d := d)).le
      have hEopp : 0 ≤ E+A'+β*attenuation r p u d*B' := by positivity
      by_cases hz : w p = 0
      · have hspeed : k.speed p = 0 := le_antisymm (hz ▸ (k.speedBound p).2) (k.speedBound p).1
        simp [hz, hspeed, influence]
      · have hwp' : 0 < w p := lt_of_le_of_ne hwp (Ne.symm hz)
        by_cases hp : p ∈ k.mixed
        · simp only [hp, ite_true, mul_zero]
          exact mul_nonneg hrate hEopp
        · let U := observable r C (insert p k.mixed) (line k.start k.speed t)
          have hU : Independent p U := observable_independent r C _ _ (Finset.mem_insert_self p k.mixed)
          have hR := feasible_R r H η c D x β p (hr p) k.density k.feasible hβ
          have hL := feasible_L r H η c D x β p (hr p) k.density k.feasible hβ hη hu.le hu' (hshift p hwp')
          let kR : κ := ⟨channel r p 0 k.density, insert p k.mixed, k.start, k.speed,
            hR, k.startBound, k.speedBound⟩
          have hpR : σ * centered r (channel r p 0 k.density) U ≤ E := hf kR
          have hpL : (-σ) * centered r (channel r p u k.density) U ≤ A'+β*attenuation r p u d*B' :=
            hopposite p hwp' _ hL _ _ (line_in_amplitude k.startBound k.speedBound ht)
          simp only [hp, ite_false]
          change σ * (k.speed p * centered r k.density (fun s => eig r p (s p) * U s)) ≤ _
          rw [channel_difference r p (hr p) hu k.density U hU]
          calc
            _ = influence r u k.speed p * (σ * centered r (channel r p 0 k.density) U +
                (-σ) * centered r (channel r p u k.density) U) := by unfold influence; ring
            _ ≤ influence r u k.speed p * (E+A'+β*attenuation r p u d*B') := by
              apply mul_le_mul_of_nonneg_left _ (influence_nonneg r p (hr p) hu _ (k.speedBound p).1)
              linarith
            _ ≤ _ := mul_le_mul_of_nonneg_right (influence_mono r p (hr p) hu w k.speed (k.speedBound p).2) hEopp
    calc
      f' k t = ∑ p : ι, σ * (if p ∈ k.mixed then 0 else k.speed p *
          centered r k.density (fun s => eig r p (s p) * observable r C (insert p k.mixed)
            (line k.start k.speed t) s)) := by simp only [f', Finset.mul_sum]
      _ ≤ ∑ p : ι, influence r u w p * (E+A'+β*attenuation r p u d*B') :=
        Finset.sum_le_sum (fun p _ => hterm p)
      _ = (∑ p : ι, influence r u w p) * (E+A') +
          β*B'*(∑ p : ι, influence r u w p * attenuation r p u d) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ m*(E+A') + β*B'*(m*b) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hmass (by positivity)
        · exact mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = _ := by ring
  have hfinal := affine_at_one f f' hA hB hA' hB' hβ.le hm hb hM hα h0 hbd hder hstep
  intro S hS R lam hlam
  let v := fun p => min (lam p) (a p)
  let z := fun p => lam p - v p
  have hv : InAmplitude a v := by
    intro p
    exact ⟨le_min (hlam p).1 (ha p), min_le_right _ _⟩
  have hz : InAmplitude w z := by
    intro p
    change 0 ≤ lam p - min (lam p) (a p) ∧ lam p - min (lam p) (a p) ≤ w p
    by_cases h : lam p ≤ a p
    · rw [min_eq_left h, sub_self]
      exact ⟨le_rfl, hw p⟩
    · rw [min_eq_right (le_of_not_ge h)]
      constructor <;> linarith [(hlam p).2]
  let k : κ := ⟨S,R,v,z,hS,hv,hz⟩
  have hterminal : line v z 1 = lam := by funext p; simp [line,z]
  have hF := hfinal k
  change σ * centered r S (observable r C R (line v z 1)) ≤ _ at hF
  rwa [hterminal] at hF

end
end Second.Flow


