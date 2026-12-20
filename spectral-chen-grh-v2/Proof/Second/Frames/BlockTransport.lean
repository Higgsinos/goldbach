import Second.Frames.BaseBlocks
import Second.Frames.PairCharacters
import Second.Frames.MatrixSource

/-! Removing principal base coordinates preserves the evaluations on the
physical rows. Complete remaining blocks are reindexed by the actual
smaller coprime modulus. -/
open scoped BigOperators Classical
open Finset DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)

variable {s : Finset ℕ}

def blockPrimes (t : Finset s) : Finset ℕ := t.image Subtype.val

theorem blockPrimes_subset (t : Finset s) : blockPrimes t⊆s := by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
  exact q.property

def blockIndex (t : Finset s) : t ≃ blockPrimes t where
  toFun p := ⟨p.val.val,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩
  invFun p := ⟨⟨p.val,blockPrimes_subset t p.property⟩,by
    obtain ⟨q,hq,he⟩:=mem_image.mp p.property
    have h : q=⟨p.val,blockPrimes_subset t p.property⟩ := Subtype.ext he
    exact h ▸ hq⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := Subtype.ext rfl

def blockToLocal (t : Finset s) : BlockFamily t ≃ LocalFamily (blockPrimes t) where
  toFun χ p := χ ((blockIndex t).symm p)
  invFun χ p := χ (blockIndex t p)
  left_inv χ := by funext p; rfl
  right_inv χ := by funext p; rfl

theorem blockToLocal_principal (t : Finset s) : blockToLocal t (fun _=>1)=fun _=>1 := rfl

theorem extendBlock_one_iff (t : Finset s) (χ : BlockFamily t) :
    extendBlock t χ=(fun _=>1) ↔ χ=(fun _=>1) := by
  constructor
  · intro h
    funext p
    simpa [extendBlock,p.property] using congrFun h p.val
  · rintro rfl
    funext p
    by_cases hp:p∈t <;> simp [extendBlock,hp]

theorem block_eval (t : Finset s) (χ : BlockFamily t) {n : ℕ}
    (hunit : n.Coprime (level s)) :
    localEval s (extendBlock t χ) n=localEval (blockPrimes t) (blockToLocal t χ) n := by
  unfold localEval
  have hprincipal (p : s) (hp : p∉t) : extendBlock t χ p n=1 := by
    rw [extendBlock,dif_neg hp]
    apply MulChar.one_apply
    rw [ZMod.isUnit_iff_coprime]
    exact hunit.of_dvd_right (show p.val∣level s from dvd_prod_of_mem (fun q : ℕ=>q) p.property)
  calc
    _ = ∏ p∈t,extendBlock t χ p n := by
      rw [←prod_filter_mul_prod_filter_not univ (fun p:s=>p∈t) (fun p=>extendBlock t χ p n)]
      have hh : (univ.filter (fun p:s=>p∈t))=t := by ext p; simp
      rw [hh]
      rw [prod_eq_one (fun p hp=>hprincipal p (mem_filter.mp hp).2),mul_one]
    _ = ∏ p : t,χ p n := by
      rw [←prod_coe_sort t (fun p=>extendBlock t χ p n)]
      apply prod_congr rfl
      intro p hp
      simp [extendBlock,p.property]
    _ = _ := by
      exact Equiv.prod_comp (blockIndex t) (fun p: blockPrimes t=>(blockToLocal t χ p) n)

end
end Second.Frames
