import Second.Frames.WeightedJoint

/-! The local principal-coordinate bonus is expanded into complete
orthogonal character blocks. The weights of the blocks are determined by
the local mask coefficients. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

variable {s : Finset ℕ}

def blockWeight (t : Finset s) : ℝ :=
  (∏ p∈t,1/((p.val:ℝ)-2)) * ∏ p∈(univ\t),((p.val:ℝ)-3)/((p.val:ℝ)-2)

def outsidePrincipal (t : Finset s) (ψ : LocalFamily s) : Prop :=
  ∀ p : s, p∉t → ψ p=1

instance (t : Finset s) (ψ : LocalFamily s) : Decidable (outsidePrincipal t ψ) :=
  Classical.propDecidable _

theorem blockWeight_nonneg (h3 : ∀ p∈s,3≤p) (t : Finset s) : 0≤blockWeight t := by
  unfold blockWeight
  apply mul_nonneg
  · apply prod_nonneg
    intro p hp
    have hh : (3:ℝ)≤p.val := by exact_mod_cast h3 p.val p.property
    exact div_nonneg (by norm_num) (by linarith)
  · apply prod_nonneg
    intro p hp
    have hh : (3:ℝ)≤p.val := by exact_mod_cast h3 p.val p.property
    exact div_nonneg (by linarith) (by linarith)

theorem majorBase_blocks (ψ : LocalFamily s) :
    majorBase s ψ=∑ t∈(univ : Finset s).powerset,if outsidePrincipal t ψ then blockWeight t else 0 := by
  unfold majorBase majorLocal
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro t ht
  unfold blockWeight
  by_cases h : outsidePrincipal t ψ
  · rw [ite_eq_left h]
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [ite_eq_left (h p (mem_sdiff.mp hp).2)]
  · rw [ite_eq_right h]
    unfold outsidePrincipal at h
    push Not at h
    obtain ⟨p,hp,hχ⟩:=h
    rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ p,hp⟩) (ite_eq_right hχ),mul_zero]

theorem majorBase_sum_blocks (s : Finset ℕ) (F : LocalFamily s→ℝ) :
    (∑ ψ : LocalFamily s,majorBase s ψ*F ψ)=
      ∑ t∈(univ : Finset s).powerset,blockWeight t*
        ∑ ψ∈univ.filter (outsidePrincipal t),F ψ := by
  simp_rw [majorBase_blocks,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro ψ hψ
  by_cases h:outsidePrincipal t ψ <;> simp [h]

abbrev BlockFamily (t : Finset s) := ∀ p : t, DirichletCharacter ℂ p.val.val

def extendBlock (t : Finset s) (χ : BlockFamily t) : LocalFamily s :=
  fun p=>if hp : p∈t then χ ⟨p,hp⟩ else 1

theorem extendBlock_outside (t : Finset s) (χ : BlockFamily t) : outsidePrincipal t (extendBlock t χ) := by
  intro p hp
  simp [extendBlock,hp]

theorem extendBlock_injective (t : Finset s) : Function.Injective (extendBlock t) := by
  intro χ ψ h
  funext p
  have hh:=congrFun h p.val
  simpa [extendBlock,p.property] using hh

theorem block_image (t : Finset s) :
    (univ : Finset (BlockFamily t)).image (extendBlock t)=univ.filter (outsidePrincipal t) := by
  ext ψ
  simp only [mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨χ,rfl⟩; exact extendBlock_outside t χ
  · intro hψ
    refine ⟨fun p=>ψ p.val,?_⟩
    funext p
    by_cases hp:p∈t
    · simp [extendBlock,hp]
    · exact (by simp [extendBlock,hp] : extendBlock t (fun p=>ψ p.val) p=1).trans (hψ p hp).symm

theorem complete_block_sum (t : Finset s) (F : LocalFamily s→ℝ) :
    (∑ ψ∈univ.filter (outsidePrincipal t),F ψ)=∑ χ : BlockFamily t,F (extendBlock t χ) := by
  rw [←block_image,sum_image (extendBlock_injective t).injOn]

theorem majorBase_complete_blocks (s : Finset ℕ) (F : LocalFamily s→ℝ) :
    (∑ ψ : LocalFamily s,majorBase s ψ*F ψ)=
      ∑ t∈(univ : Finset s).powerset,blockWeight t*∑ χ : BlockFamily t,F (extendBlock t χ) := by
  rw [majorBase_sum_blocks]
  exact sum_congr rfl fun t _=>by rw [complete_block_sum]

end
end Second.Frames
