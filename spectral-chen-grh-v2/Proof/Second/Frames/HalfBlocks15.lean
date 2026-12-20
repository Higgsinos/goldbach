import Second.Frames.BlockJoint
import Second.Frames.HalfRectangles

/-! The mask over 3 and 5 has exactly the two complete nonzero blocks.
The resulting coefficients are retained as 2/3 and 1/3 before character
orthogonality, hence 4/3 and 8/3 after taking the block cardinalities. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def p3 : halfBase := ⟨3,by simp [halfBase]⟩
def p5 : halfBase := ⟨5,by simp [halfBase]⟩
def block3 : Finset halfBase := {p3}
def block15 : Finset halfBase := univ

theorem p35_ne : p3≠p5 := by intro h; have he:=congrArg Subtype.val h; norm_num [p3,p5] at he

theorem halfBase_univ : (univ : Finset halfBase)={p3,p5} := by
  ext p
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  have hh : p.val=3∨p.val=5 := by simpa [halfBase] using p.property
  exact hh.elim (fun h=>Or.inl (Subtype.ext h)) (fun h=>Or.inr (Subtype.ext h))

theorem block3_PR : blockPrimes block3={3} := by norm_num [blockPrimes,block3,p3]
theorem block15_PR : blockPrimes block15=halfBase := by
  unfold block15 blockPrimes
  ext p
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨q,rfl⟩; exact q.property
  · intro hp; exact ⟨⟨p,hp⟩,rfl⟩

theorem block3_level : level (blockPrimes block3)=3 := by rw [block3_PR]; rfl
theorem block15_level : level (blockPrimes block15)=15 := by rw [block15_PR,halfBase_level]

theorem halfBlock_weights (F : Finset halfBase→ℝ) :
    (∑ t∈(univ : Finset halfBase).powerset,blockWeight t*F t)=2/3*F block3+1/3*F block15 := by
  have huniv:=halfBase_univ
  have hp : (univ : Finset halfBase).powerset={∅,{p3},{p5},{p3,p5}} := by decide +kernel
  have h3 : blockWeight ({p3}:Finset halfBase)=2/3 := by
    unfold blockWeight
    rw [huniv]
    have he : ({p3,p5}:Finset halfBase)\{p3}={p5} := by decide +kernel
    rw [he]
    norm_num [p3,p5]
  have h15 : blockWeight ({p3,p5}:Finset halfBase)=1/3 := by
    unfold blockWeight
    rw [huniv,sdiff_self]
    change (∏ p∈({p3,p5}:Finset halfBase),1/((p.val:ℝ)-2))*1=1/3
    rw [mul_one,prod_insert (by simpa using p35_ne)]
    norm_num [p3,p5]
  have h5 : blockWeight ({p5}:Finset halfBase)=0 := by
    unfold blockWeight
    rw [huniv]
    have he : ({p3,p5}:Finset halfBase)\{p5}={p3} := by decide +kernel
    rw [he]
    norm_num [p3,p5]
  have h0 : blockWeight (∅:Finset halfBase)=0 := by
    unfold blockWeight
    rw [huniv,prod_empty,one_mul,sdiff_empty,prod_insert (by simpa using p35_ne)]
    norm_num [p3,p5]
  rw [hp]
  rw [sum_insert (by decide +kernel),sum_insert (by decide +kernel),
    sum_insert (by decide +kernel),sum_singleton,h0,h3,h5,h15,zero_mul,zero_add,zero_mul,zero_add]
  rw [block3,block15,huniv]

end
end Second.Frames

