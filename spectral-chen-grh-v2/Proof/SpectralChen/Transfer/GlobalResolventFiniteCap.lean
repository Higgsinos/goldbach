import SpectralChen.Transfer.GlobalResolventFinite
import SpectralChen.Transfer.GlobalResolventReflect

/-! The finite side allows the selected list to contain 3, 5 and 7.
The local g is now at most 1/2. The signed perturbation costs at most
4 λ₁ times the integer lattice bound. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep

private theorem error_advance {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 2*l*(g*C)) (hb : |b-b₀| ≤ 2*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 4*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 2*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 2*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 2*l*g + g + 2*l + 1 ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') (sub_nonneg.mpr hl')]
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ha (abs_sub _ _)).trans
  rw [abs_mul (g*l) a,abs_mul (g*l) b,abs_of_nonneg (mul_nonneg hg hl)]
  have hgl := mul_nonneg hg hl
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha' hgl)
    (mul_le_mul_of_nonneg_left hb' hgl))).trans
  linarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hgl hc)]

variable {N : ℕ} {A : List ℕ} {F : Average} {C : ℝ}

theorem all_error (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 3 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      4*l i*(C*(A.map g).prod) := by
  induction A generalizing F C i with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self,abs_zero]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    positivity
  | cons p A ih =>
    have ha : ∀ q ∈ A, 3 ≤ q := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    have hp : (3:ℝ) ≤ p := by exact_mod_cast hA p (List.mem_cons_self ..)
    have hg : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    have hg' : g p ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₀ : HitsBound N F A C := fun J hJ => h J (List.Sublist.cons p hJ)
    let G := restrictBy F (hit N p)
    have h₁ : HitsBound N G A (g p*C) := by
      intro J hJ
      have hj := h (p::J) (List.Sublist.cons_cons p hJ)
      have he : G (bits N J) = F (bits N (p::J)) := by
        unfold G
        rw [restrictBy_apply]
        congr 1
      rw [he]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using hj
    have hp₀ := ih h₀ hc ha (i+1)
    have hp₁ := ih h₁ (mul_nonneg hg hc) ha (i+1)
    have hprod : 0 ≤ (A.map g).prod := by
      apply List.prod_nonneg
      intro a ha'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact (g_pos (show 3 ≤ q by have := ha q hq; omega)).1.le
    have hEq : packet (hit N) g l i (p::A) =
        (1+g p*l i) • (fun ω => hit N p ω * packet (hit N) g l (i+1) A ω) -
        (g p*l i) • packet (hit N) g l (i+1) A := by
      funext ω
      simp only [packet,reading,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hb : F (bits N (p::A)) = G (bits N A) := by
      unfold G
      rw [restrictBy_apply]
      congr 1
    have hr : C * ((p::A).map g).prod = g p * (C * (A.map g).prod) := by
      simp [mul_left_comm]
    rw [hr,hEq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hb]
    apply error_advance hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact h₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)



def joint (N : ℕ) (I J : List ℕ) (ω : Outcome) :=
  prefixMask N I ω * bits N J ω

def unitPrice (D : Sample) (s : ℝ) := s * D.M / D.Q.totient

structure Lattice (D : Sample) (s cap k : ℝ) (R : List ℕ) : Prop where
  large : 1 ≤ D.L
  scale : 1 ≤ D.C
  coeff : 0 < s
  conductor : 0 < D.Q
  odd : ∀ p ∈ R, 3 ≤ p
  budget : 1 ≤ k
  small : 4*D.lam 1*k ≤ (cap-1)*v R
  actual : ∀ J I A, R = J ++ I → A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) →
    0 ≤ D.μ (joint D.N I A) ∧
    D.μ (joint D.N I A) ≤ k * unitPrice D s * (A.map g).prod
  reference : ∀ J I A, R = J ++ I → A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) →
    0 ≤ D.μ₀ (joint D.N I A) ∧
    D.μ₀ (joint D.N I A) ≤ unitPrice D s * (A.map g).prod ∧
    D.μ₀ (joint D.N I A) ≤ D.C * v I * unitPrice D s * (A.map g).prod

namespace Lattice
variable {D : Sample} {s cap k : ℝ} {R J I : List ℕ} (h : Lattice D s cap k R)
include h

theorem pair (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N) :
    -value D s I A ≤ cap ∧ value D s I A * v I ≤ k + 4*D.lam 1*k := by
  have hc : 0 < D.C := lt_of_lt_of_le zero_lt_one h.scale
  have hs := h.coeff
  have hq := Nat.totient_pos.mpr h.conductor
  have hm : 0 < D.M := by unfold Sample.M; split <;> norm_num
  have hu : 0 < unitPrice D s := by unfold unitPrice; positivity
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.budget
  have ho : ∀ p ∈ A, 3 ≤ p := fun p hp => h.odd p (by simp [he,ha.subset hp])
  have hG := g_product_pos ho
  have hcancel : D.factor A * (unitPrice D s * (A.map g).prod) = s / D.C := by
    unfold Sample.factor unitPrice
    rw [mul_mul_mul_comm,factor_cancel ho]
    field_simp
  have hf : 0 ≤ D.factor A :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) hcancel.ge) (mul_pos hu hG)
  have hbound : HitsBound D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N I)) A
      (k * unitPrice D s) := by
    intro K hj
    have hJ := g_product_pos (A:=K) fun p hp => ho p (hj.subset hp)
    have hact' := fun p hp => hact p (hj.subset hp)
    obtain ⟨a,b⟩ := h.actual J I K he (hj.trans ha) hact'
    obtain ⟨c,d,_⟩ := h.reference J I K he (hj.trans ha) hact'
    have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le h.budget) hJ.le
    change |D.μ (joint D.N I K) - D.μ₀ (joint D.N I K)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a,d,hd],by linarith only [b,c]⟩
  obtain ⟨a,b⟩ := h.actual J I A he ha hact
  obtain ⟨c,_,d⟩ := h.reference J I A he ha hact
  have hE := all_error hbound (mul_pos hk hu).le ho (lam_small h.large) 1
  let W := D.μ (joint D.N I A) - D.μ₀ (joint D.N I A)
  have hF : |E D I A - D.factor A * W| ≤ 4*D.lam 1*k*s := by
    unfold E SignedStep.measure
    rw [←mul_sub,abs_mul,abs_of_nonneg hf]
    apply (mul_le_mul_of_nonneg_left hE hf).trans
    have hl := (lam_small h.large 1).1
    calc
      _ = (4*D.lam 1*k) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by
        rw [hcancel]
        exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) (by positivity)
  have hI : ∀ p ∈ J ++ I, 3 ≤ p := he ▸ h.odd
  have hv : 0 < v I := by
    have ho' : ∀ p ∈ I, 3 ≤ p := fun p hp => hI p (by simp [hp])
    clear * - ho'
    induction I with
    | nil => simp [v]
    | cons a I ih =>
      rw [v]
      exact mul_pos (sub_pos.mpr (g_pos (ho' a List.mem_cons_self)).2)
        (ih fun q hq => ho' q (List.mem_cons_of_mem _ hq))
  have hl := (lam_small h.large 1).1
  have hV : v R ≤ v I := by rw [he]; exact v_mono hI
  have hcap : 0 ≤ cap-1 := by
    have hpos : 0 < v R := by
      have hd := h.odd
      clear * - hd
      induction R with
      | nil => simp [v]
      | cons a R ih =>
        rw [v]
        exact mul_pos (sub_pos.mpr (g_pos (hd a List.mem_cons_self)).2)
          (ih fun q hq => hd q (List.mem_cons_of_mem _ hq))
    exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h.small) hpos
  have hsmall := h.small.trans (mul_le_mul_of_nonneg_left hV hcap)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hF
  unfold W at hlo hhi
  constructor
  · have hM : D.factor A * D.μ₀ (joint D.N I A) ≤ v I * s := calc
      _ ≤ _ := mul_le_mul_of_nonneg_left d hf
      _ = (D.C * v I) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ = _ := by rw [hcancel]; field_simp
    unfold value
    rw [←neg_div,div_le_iff₀ (by positivity)]
    linarith only [hlo,hM,mul_nonneg hf a,mul_le_mul_of_nonneg_right hsmall hs.le]
  · have hM : D.factor A * D.μ (joint D.N I A) ≤ k * s := calc
      _ ≤ _ := mul_le_mul_of_nonneg_left b hf
      _ = k * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by rw [hcancel]; exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) hk.le
    unfold value
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_trans _ (show (k + 4*D.lam 1*k)*s*v I ≤ _ by exact le_of_eq (by ring))
    apply mul_le_mul_of_nonneg_right _ hv.le
    linarith only [hhi,hM,mul_nonneg hf c]

theorem cap_bound : Cap D s cap R :=
  fun _ _ _ he ha hact => (h.pair he ha hact).1

theorem seed {t h' U : ℝ} (hu : k + 4*D.lam 1*k ≤ U) :
    Covers D s t h' R [] (fun _ => (U,cap)) := by
  intro A ha hact _ _
  have hr := h.pair (I:=[]) (J:=R) (by simp) ha hact
  exact ⟨le_trans (by simpa [v] using hr.2) hu,hr.1⟩

end Lattice
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Lattice.seed
