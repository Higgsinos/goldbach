import SpectralChen.Transfer.GlobalResolventLattice

noncomputable section
namespace SpectralChen.Resolvent
open Finset

def prob (N : ℕ) (I : List ℕ) := independent I (prefixMask N I)

theorem prob_cons {N p : ℕ} {I : List ℕ} (h : (p::I).Nodup) :
    prob N (p::I) = (if p ∣ N then 1 else 1-g p) * prob N I := by
  obtain ⟨hn,hi⟩ := List.nodup_cons.mp h
  have hp : p ∉ I.toFinset.filter (fun p => ¬p ∣ N) := by simp [hn]
  unfold prob
  rw [independent_mask h,independent_mask hi,List.toFinset_cons,filter_insert]
  by_cases hd : p ∣ N <;> simp [hd,prod_insert hp]

theorem prob_range {N : ℕ} {I : List ℕ} (h : I.Nodup) (ho : ∀ p ∈ I, 3 ≤ p) :
    v I ≤ prob N I ∧ prob N I ≤ 1 ∧ 0 < v I := by
  induction I with
  | nil => simp [prob,independent_mask h,v]
  | cons p I ih =>
    rw [v,prob_cons h]
    obtain ⟨h1,h2,h3⟩ := ih (List.nodup_cons.mp h).2 (fun a ha => ho a (List.mem_cons_of_mem p ha))
    have hg := g_pos (ho p List.mem_cons_self)
    have hg1 := sub_pos.mpr hg.2
    have hg2 : 1-g p ≤ 1 := by linarith [hg.1]
    have h4 : 1-g p ≤ if p ∣ N then (1:ℝ) else 1-g p := by split <;> simp [hg2]
    have h5 : (if p ∣ N then (1:ℝ) else 1-g p) ≤ 1 := by split <;> simp [hg2]
    exact ⟨mul_le_mul h4 h1 h3.le (hg1.le.trans h4),
      mul_le_one₀ h5 (h3.le.trans h1) h2,mul_pos hg1 h3⟩

theorem prob_prefix {N : ℕ} {J I : List ℕ} (h : (J ++ I).Nodup)
    (ho : ∀ p ∈ J ++ I, 3 ≤ p) :
    prob N I * v (J ++ I) ≤ prob N (J ++ I) * v I := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.cons_append] at h ho ⊢
    have ht := (List.nodup_cons.mp h).2
    have hu : ∀ a ∈ J ++ I, 3 ≤ a := fun a ha => ho a (List.mem_cons_of_mem _ ha)
    have hv : 0 < v I := (prob_range (N:=N) (ht.sublist (List.sublist_append_right J I))
      (fun a ha => hu a (by simp [ha]))).2.2
    have hp := prob_range (N:=N) ht hu
    have hg := g_pos (ho p List.mem_cons_self)
    have hd : 1-g p ≤ if p ∣ N then (1:ℝ) else 1-g p := by split <;> linarith [hg.1]
    rw [prob_cons h,v]
    linarith only [mul_le_mul_of_nonneg_left (ih ht hu) (sub_nonneg.mpr hg.2.le),
      mul_le_mul_of_nonneg_right hd (mul_nonneg (hp.2.2.le.trans hp.1) hv.le)]

private theorem mask_fixed {p : ℕ} {I : List ℕ} (hn : p ∉ I)
    (N : ℕ) (x : ℝ) (ω : Outcome) :
    prefixMask N I (Function.update ω p x) = prefixMask N I ω := by
  induction I with
  | nil => rfl
  | cons q I ih =>
    simp only [List.mem_cons,not_or] at hn
    simp [prefixMask,SignedStep.extend,hit,Function.update_of_ne (Ne.symm hn.1),ih hn.2]

theorem mixed_hits {N : ℕ} {J I A : List ℕ} (hd : (J ++ I).Nodup)
    (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    independent (J ++ I) (fun ω => prefixMask N I ω * bits N A ω) =
      prob N I * (A.map g).prod := by
  induction ha with
  | slnil => simp [prob,bits]
  | cons p ha ih =>
    rename_i A J
    rw [List.cons_append] at hd ⊢
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hI : p ∉ I := fun h => hn (by simp [h])
    have hp : p ∉ A := fun h => hn (by simp [ha.subset h])
    have hfix (x : ℝ) : fixBit p x (fun ω => prefixMask N I ω * bits N A ω) =
        (fun ω => prefixMask N I ω * bits N A ω) := by
      funext ω
      simp only [fixBit,mask_fixed hI,bits_update hp]
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,hfix,ih ht hact]
    ring
  | cons_cons p ha ih =>
    rename_i A J
    rw [List.cons_append] at hd ⊢
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hI : p ∉ I := fun h => hn (by simp [h])
    have hp : p ∉ A := fun h => hn (by simp [ha.subset h])
    have hc := hact p List.mem_cons_self
    have hx : ∀ a ∈ A, ¬a ∣ N := fun a h => hact a (List.mem_cons_of_mem _ h)
    have hfix (x : ℝ) : fixBit p x (fun ω => prefixMask N I ω * bits N (p::A) ω) =
        x • (fun ω => prefixMask N I ω * bits N A ω) := by
      funext ω
      have hb (u : Outcome) : bits N (p::A) u = hit N p u * bits N A u := rfl
      simp only [fixBit,hb,mask_fixed hI,bits_update hp,Pi.smul_apply,smul_eq_mul]
      simp [hit,hc,mul_left_comm]
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,hfix,one_smul,zero_smul,map_zero,
      ih ht hx,List.map_cons,List.prod_cons]
    ring

end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.mixed_hits
