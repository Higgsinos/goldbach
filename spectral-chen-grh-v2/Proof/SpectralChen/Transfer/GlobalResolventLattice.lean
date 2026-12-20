import SpectralChen.Transfer.GlobalResolventReference

/-! The lattice loss caused by signed coordinates. The expansion only
needs absolute observations of complete hit sets. No character estimate
is used here. -/
noncomputable section
namespace SpectralChen.Resolvent
open SignedStep

def restrictBy (F : Average) (B : Outcome → ℝ) : Average where
  toFun f := F (fun ω => B ω * f ω)
  map_add' := by
    intro f h
    simp only [Pi.add_apply,mul_add]
    exact F.map_add (fun ω => B ω*f ω) (fun ω => B ω*h ω)
  map_smul' := by
    intro c f
    have e : (fun ω => B ω * (c • f) ω) = c • (fun ω => B ω*f ω) := by
      funext ω
      simp [mul_left_comm]
    rw [e,map_smul,RingHom.id_apply]

theorem restrictBy_apply (F : Average) (B f : Outcome → ℝ) :
    restrictBy F B f = F (fun ω => B ω * f ω) := rfl

private theorem error_advance {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/8) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 1.25*l*(g*C)) (hb : |b-b₀| ≤ 1.25*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 2.5*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 1.25*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 1.25*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 1.25*l*g + g + 1.25*l + 1 ≤ 1.25 := by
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

def HitsBound (N : ℕ) (F : Average) (A : List ℕ) (C : ℝ) : Prop :=
  ∀ J : List ℕ, J.Sublist A → |F (bits N J)| ≤ C * (J.map g).prod

theorem HitsBound.packet_error (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 9 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      2.5*l i*(C*(A.map g).prod) := by
  induction A generalizing F C i with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self,abs_zero]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    positivity
  | cons p A ih =>
    have ha : ∀ q ∈ A, 9 ≤ q := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    have hp : (9:ℝ) ≤ p := by exact_mod_cast hA p (List.mem_cons_self ..)
    have hg : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    have hg' : g p ≤ 1/8 :=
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

theorem lam_small {D : Sample} (hL : 1 ≤ D.L) (i : ℕ) :
    0 ≤ D.lam i ∧ D.lam i ≤ 1/100 ∧ D.lam (i+1) = D.lam i / 2 := by
  unfold Sample.lam
  have h : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_,?_⟩
  · have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hL) (pow_nonneg
      (by norm_num : (0:ℝ) ≤ 2) i)
    linarith
  · rw [pow_succ,div_div]
    ring

theorem Sample.packet_estimate {D : Sample} (hL : 1 ≤ D.L)
    {I A : List ℕ} (hA : ∀ p ∈ A, 9 ≤ p) {C : ℝ} (hc : 0 ≤ C)
    (h : HitsBound D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N (I ++ seven))) A C)
    (hf : 0 ≤ D.factor A) :
    -D.E I A ≤ D.factor A *
      (-(restrictBy (D.μ - D.μ₀) (prefixMask D.N (I ++ seven)) (bits D.N A)) +
        (2.5 * D.lam 1) * (C * (A.map g).prod)) := by
  have h₁ := (abs_le.mp (h.packet_error hc hA (lam_small hL) 1)).1
  unfold Sample.E SignedStep.measure
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hf
  simp only [restrictBy_apply] at h₁ ⊢
  linarith only [h₁]

end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.Sample.packet_estimate
