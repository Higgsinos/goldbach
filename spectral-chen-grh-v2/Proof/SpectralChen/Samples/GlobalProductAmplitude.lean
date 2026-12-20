import SpectralChen.Transfer.GlobalResolventReference

/-! A modulus-dependent estimate for a signed packet. A missing
factor p can raise the progression cost by √p. The amplitude g p
already pays for this increase. -/
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.SignedStep
open Real

structure ModulusCost (F : ℕ → ℝ) : Prop where
  pos : ∀ d, 0 ≤ F d
  down : ∀ p d, 3 ≤ p → F (p*d) ≤ F d
  up : ∀ p d, 3 ≤ p → g p * F d ≤ F (p*d)

def ProductBound (N : ℕ) (Δ : Average) (K : List ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ J : List ℕ, J.Nodup → J ⊆ K → (∀ p ∈ J, ¬p ∣ N) → |Δ (bits N J)| ≤ F J.prod

namespace ProductBound

variable {N : ℕ} {Δ : Average} {K I A J : List ℕ} {F : ℕ → ℝ}

theorem any (h : ProductBound N Δ K F) (hf : ModulusCost F) (hJ : J.Nodup) (hs : J ⊆ K) :
    |Δ (bits N J)| ≤ F J.prod := by
  by_cases ha : ∀ p ∈ J, ¬p ∣ N
  · exact h J hJ hs ha
  push Not at ha
  obtain ⟨p,hp,hd⟩ := ha
  have he : bits N J = 0 := by
    funext ω
    have hm : (0:ℝ) ∈ J.map (fun r => hit N r ω) :=
      List.mem_map.mpr ⟨p,hp,by simp [hit,hd]⟩
    exact List.prod_eq_zero hm
  rw [he,map_zero,abs_zero]
  exact hf.pos _

theorem mask_bound (h : ProductBound N Δ K F) (hf : ModulusCost F)
    (ho : ∀ p ∈ I, 3 ≤ p)
    (hd : (I ++ J).Nodup) (hs : I ++ J ⊆ K) :
    |Δ (fun ω => prefixMask N I ω * bits N J ω)| ≤ 2^I.length * F J.prod := by
  induction I generalizing J with
  | nil =>
    simp only [List.nil_append] at hd hs
    simpa [prefixMask] using h.any hf hd hs
  | cons p I ih =>
    rw [List.cons_append] at hd hs
    have hs' : I ++ J ⊆ K := fun _ hx => hs (List.mem_cons_of_mem _ hx)
    have ho' : ∀ r ∈ I, 3 ≤ r := fun r hr => ho r (List.mem_cons_of_mem p hr)
    have ha := ih (J:=J) ho' (List.nodup_cons.mp hd).2 hs'
    have hb := ih (J:=p::J) ho' (List.perm_middle.nodup_iff.mpr hd)
      (fun _ hx => hs (List.perm_middle.mem_iff.mp hx))
    have he : (fun ω => prefixMask N (p::I) ω * bits N J ω) =
        (fun ω => prefixMask N I ω * bits N J ω) -
        (fun ω => prefixMask N I ω * bits N (p::J) ω) := by
      funext ω
      simp only [Pi.sub_apply,prefixMask,extend,bits,List.map_cons,List.prod_cons]
      ring
    rw [he,map_sub,List.length_cons,pow_succ]
    rw [List.prod_cons] at hb
    have hprice := mul_le_mul_of_nonneg_left (hf.down p J.prod (ho p List.mem_cons_self))
      (by positivity : (0:ℝ) ≤ 2^I.length)
    exact (abs_sub _ _).trans (by linarith only [ha,hb,hprice])

theorem packet_bound (h : ProductBound N Δ K F) (hf : ModulusCost F)
    (D : Sample) (hL : 1 ≤ D.L)
    (ho : ∀ p ∈ I, 3 ≤ p) (hp : ∀ p ∈ A, 3 ≤ p)
    (hd : (A ++ (I ++ J)).Nodup) (hs : A ++ (I ++ J) ⊆ K) (n : ℕ) :
    |Δ (fun ω => packet (hit N) g D.lam n A ω * (prefixMask N I ω * bits N J ω))| ≤
      (1 + 4 * D.lam n) * (2^I.length * F (A.prod * J.prod)) := by
  induction A generalizing n J with
  | nil =>
    simp only [List.nil_append] at hd hs
    simp only [packet,List.prod_nil,one_mul]
    have hF := hf.pos J.prod
    have hlam : 0 ≤ D.lam n := by unfold Sample.lam; positivity
    exact (h.mask_bound hf ho hd hs).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  | cons p A ih =>
    rw [List.cons_append] at hd hs
    have hp' := g_pos (hp p List.mem_cons_self)
    have hA : ∀ r ∈ A, 3 ≤ r := fun r hr => hp r (List.mem_cons_of_mem p hr)
    have ha := ih (J:=J) hA (List.nodup_cons.mp hd).2
      (fun _ hx => hs (List.mem_cons_of_mem p hx)) (n+1)
    have he' : (A ++ (I ++ p :: J)).Perm (p :: (A ++ (I ++ J))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    have hb := ih (J:=p::J) hA (he'.nodup_iff.mpr hd)
      (fun _ hx => hs (he'.mem_iff.mp hx)) (n+1)
    let T := fun J' : List ℕ => fun ω =>
      packet (hit N) g D.lam (n+1) A ω * (prefixMask N I ω * bits N J' ω)
    let c := g p * D.lam n
    have he : (fun ω => packet (hit N) g D.lam n (p::A) ω * (prefixMask N I ω * bits N J ω)) =
        (1+c) • T (p::J) - c • T J := by
      funext ω
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,T,bits,List.map_cons,List.prod_cons,
        packet,reading,c]
      ring
    have hlam : 0 ≤ D.lam n := by unfold Sample.lam; positivity
    have hc : 0 ≤ c := mul_nonneg hp'.1.le hlam
    have hc' : 2*c ≤ D.lam n := by
      have hh : (3:ℝ) ≤ p := by exact_mod_cast hp p List.mem_cons_self
      have hg : g p ≤ 1/2 := by unfold g; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      unfold c
      linarith only [mul_le_mul_of_nonneg_right hg hlam]
    have hlam' : D.lam (n+1) = D.lam n / 2 := by
      unfold Sample.lam
      rw [pow_succ]
      ring
    have hlam'' : D.lam n ≤ 1/6 := by
      have h₁ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have h₂ : 1 ≤ D.L^2 := one_le_pow₀ hL
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6)
      linarith only [mul_le_mul h₁ h₂ (by norm_num) (by positivity)]
    have hcoef : (1 + c + D.lam n)*(1+4*D.lam (n+1)) ≤ 1 + 4*D.lam n := by
      rw [hlam']
      linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 1+4*(D.lam n/2)),
        mul_le_mul_of_nonneg_right hlam'' hlam]
    rw [List.prod_cons,mul_left_comm A.prod p] at hb
    have hmove := hf.up p (A.prod*J.prod) (hp p List.mem_cons_self)
    have hnext : 0 ≤ 1+4*D.lam (n+1) := by rw [hlam']; positivity
    have hmiss := mul_le_mul_of_nonneg_left hmove
      (by positivity : 0 ≤ D.lam n * (1+4*D.lam (n+1)) * 2^I.length)
    have hF := hf.pos (p*(A.prod*J.prod))
    rw [List.prod_cons,mul_assoc]
    rw [he,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (by linarith : 0 ≤ 1+c)]
    apply (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+c))
      (mul_le_mul_of_nonneg_left ha hc)).trans
    have hh := mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ 2^I.length * F (p*(A.prod*J.prod)))
    unfold c at *
    linarith only [hh,hmiss]

theorem seven_bound (h : ProductBound N Δ K F) (hf : ModulusCost F)
    (D : Sample) (hL : 4600 ≤ D.L) (hp : ∀ p ∈ A, 3 ≤ p)
    (hd : (A ++ seven).Nodup) (hs : A ++ seven ⊆ K) :
    |Δ (fun ω => prefixMask N seven ω * packet (hit N) g D.lam 1 A ω)| ≤
      128 * 1.001 * F A.prod := by
  have ho : ∀ p ∈ seven, 3 ≤ p := by simp [seven]
  have hu := h.packet_bound (I:=seven) (J:=[]) hf D (by linarith) ho hp
    (by simpa only [List.append_nil] using hd) (by simpa only [List.append_nil] using hs) 1
  have hlam : D.lam 1 ≤ 0.00025 := by
    have h1 : 0 < D.L := by linarith only [hL]
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL]
  have hlen : seven.length = 7 := rfl
  simp only [bits,List.map_nil,List.prod_nil,mul_one,hlen] at hu
  simp_rw [mul_comm (prefixMask _ _ _)]
  exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right hlam (hf.pos A.prod)])

#print axioms seven_bound
end ProductBound
end SpectralChen.Resolvent
