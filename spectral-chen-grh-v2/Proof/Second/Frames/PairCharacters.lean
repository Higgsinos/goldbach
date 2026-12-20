import Second.Frames.TwistedSource

/-! Full character blocks at coprime moduli. The arithmetic evaluation
uses zero extensions, and the product parametrization is a bijection. -/
open scoped BigOperators Classical
open Finset DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor tensor_ne_one)

variable {k l : ℕ} [NeZero k] [NeZero l] [NeZero (k*l)]

theorem tensor_mul_pair (a b : DirichletCharacter ℂ k) (c d : DirichletCharacter ℂ l) :
    tensor (a*b) (c*d)=tensor a c*tensor b d := by
  unfold tensor
  simp only [map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem tensor_inv_pair (a : DirichletCharacter ℂ k) (b : DirichletCharacter ℂ l) :
    tensor a⁻¹ b⁻¹=(tensor a b)⁻¹ := by
  unfold tensor
  simp only [map_inv,mul_inv_rev]
  exact mul_comm _ _

theorem tensor_pair_one : tensor (1:DirichletCharacter ℂ k) (1:DirichletCharacter ℂ l)=1 := by
  simp [tensor]

theorem tensor_eq_one_iff (h : k.Coprime l) (a : DirichletCharacter ℂ k) (b : DirichletCharacter ℂ l) :
    tensor a b=1 ↔ a=1 ∧ b=1 := by
  constructor
  · intro he
    constructor
    · by_contra! ha
      exact tensor_ne_one h ha b he
    · by_contra! hb
      exact nonprincipal_pair h a b (Or.inr hb) he
  · rintro ⟨rfl,rfl⟩
    exact tensor_pair_one

theorem tensor_pair_injective (h : k.Coprime l) :
    Function.Injective (fun x : DirichletCharacter ℂ k × DirichletCharacter ℂ l => tensor x.1 x.2) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ he
  have h1 : tensor (a*b⁻¹) (c*d⁻¹)=1 := by
    rw [tensor_mul_pair,tensor_inv_pair]
    change tensor a c=tensor b d at he
    rw [he,mul_inv_cancel]
  obtain ⟨h2,h3⟩:=(tensor_eq_one_iff h _ _).mp h1
  exact Prod.ext (mul_inv_eq_one.mp h2) (mul_inv_eq_one.mp h3)

def pairCharacters (h : k.Coprime l) :
    DirichletCharacter ℂ k × DirichletCharacter ℂ l ≃ DirichletCharacter ℂ (k*l) :=
  Equiv.ofBijective _ ⟨tensor_pair_injective h, (Fintype.bijective_iff_injective_and_card _).2
    ⟨tensor_pair_injective h,by
      rw [Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
        ←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_mul h]⟩ |>.2⟩

theorem pairCharacters_apply (h : k.Coprime l) (a : DirichletCharacter ℂ k) (b : DirichletCharacter ℂ l) :
    pairCharacters h (a,b)=tensor a b := rfl

theorem complete_pair_sum (h : k.Coprime l) (F : DirichletCharacter ℂ (k*l)→ℝ) :
    (∑ a : DirichletCharacter ℂ k,∑ b : DirichletCharacter ℂ l,F (tensor a b))=∑ χ,F χ := by
  calc
    _ = ∑ p∈(univ : Finset (DirichletCharacter ℂ k))×ˢ(univ : Finset (DirichletCharacter ℂ l)),F (tensor p.1 p.2) := (sum_product _ _ _).symm
    _ = _ := by
      rw [univ_product_univ]
      exact Equiv.sum_comp (pairCharacters h) F

end
end Second.Frames
