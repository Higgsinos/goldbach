import SpectralChen.Transfer.GlobalResolventMicroInput

/-! Keep every selected subproduct of the mask separate until its
moment and its spacing denominator have both been evaluated. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SignedStep Real
open SpectralChen.Intervals.Rows.Ordered

def expand (F : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [],d => F d
  | p::I,d => expand F I d + expand F I (p*d)

def bundle (F : ℕ → ℕ → ℝ) (I : List ℕ) (d a : ℕ) := expand (fun j => F j a) I d

variable {I J P A K : List ℕ} {N d : ℕ} {Δ : Average} {F : ℕ → ℕ → ℝ}

theorem bundle_cost (h : ∀ i, ModulusCost (F i)) (I : List ℕ) (d : ℕ) :
    ModulusCost (bundle F I d) := by
  induction I generalizing d with
  | nil => exact h d
  | cons p I ih =>
    exact ⟨fun a => add_nonneg ((ih d).pos a) ((ih (p*d)).pos a),
      fun q a hq => add_le_add ((ih d).down q a hq) ((ih (p*d)).down q a hq),
      fun q a hq => by
        change g q * (_+_) ≤ _+_
        rw [mul_add]
        exact add_le_add ((ih d).up q a hq) ((ih (p*d)).up q a hq)⟩

theorem expand_mask {f : ℕ → ℝ} (I : List ℕ) (d : ℕ) (J : List ℕ)
    (h : ∀ L, L.Nodup → L ⊆ I → |Δ (bits N (L ++ J))| ≤ f (L.prod*d))
    (hd : I.Nodup) :
    |Δ (fun ω => prefixMask N I ω * bits N J ω)| ≤ expand f I d := by
  induction I generalizing d J with
  | nil => simpa [expand,prefixMask] using h [] (by simp) (by simp)
  | cons p I ih =>
    obtain ⟨hn,hi⟩ := List.nodup_cons.mp hd
    have h₀ := ih d J (fun L hl hs => h L hl (fun _ hm => List.mem_cons_of_mem _ (hs hm))) hi
    have h₁ := ih (p*d) (p::J) (by
      intro L hl hs
      have hh := h (L++[p]) (by
        apply List.nodup_append.mpr
        exact ⟨hl,by simp,fun x hx y hy he => hn (by
          have : x = p := he.trans (List.mem_singleton.mp hy)
          exact this ▸ hs hx)⟩) (by
        intro x hx
        rcases List.mem_append.mp hx with hm|hm
        · exact List.mem_cons_of_mem _ (hs hm)
        · simp [List.mem_singleton.mp hm])
      simpa [List.prod_append,mul_assoc] using hh) hi
    have he : (fun ω => prefixMask N (p::I) ω * bits N J ω) =
        (fun ω => prefixMask N I ω * bits N J ω) -
        (fun ω => prefixMask N I ω * bits N (p::J) ω) := by
      funext ω
      simp only [Pi.sub_apply,prefixMask,extend,bits,List.map_cons,List.prod_cons]
      ring
    rw [he,map_sub,expand]
    exact (abs_sub _ _).trans (add_le_add h₀ h₁)

theorem expand_product (hd : I.Nodup) (hf : ∀ i, ModulusCost (F i))
    (h : ∀ L J, L.Nodup → L ⊆ I → J.Nodup → J ⊆ A →
      (∀ p ∈ L ++ J, ¬ p ∣ N) → |Δ (bits N (L++J))| ≤ F (L.prod*d) J.prod) :
    ProductBound N (restrictBy Δ (prefixMask N I)) A (bundle F I d) := by
  intro J hj hs hact
  rw [restrictBy_apply,bundle]
  apply expand_mask _ _ _ _ hd
  intro L hl hs'
  by_cases ha : ∀ p ∈ L ++ J, ¬ p ∣ N
  · exact h L J hl hs' hj hs ha
  push Not at ha
  obtain ⟨p,hp,hv⟩ := ha
  have he : bits N (L++J) = 0 := by
    funext ω
    exact List.prod_eq_zero (List.mem_map.mpr ⟨p,hp,ite_eq_left hv⟩)
  rw [he,map_zero,abs_zero]
  exact (hf _).pos _

theorem expand_le {f g : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, 0 < j → a*f j ≤ b*g j) (hd : 0 < d) (ho : ∀ p ∈ I, 0 < p) :
    a*expand f I d ≤ b*expand g I d := by
  induction I generalizing d with
  | nil => exact h d hd
  | cons p I ih =>
    have ho' : ∀ q ∈ I, 0 < q := fun q hm => ho q (List.mem_cons_of_mem _ hm)
    rw [expand,expand,mul_add,mul_add]
    exact add_le_add (ih hd ho') (ih (Nat.mul_pos (ho _ List.mem_cons_self) hd) ho')

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.expand_product
