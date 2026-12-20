import Second.Frames.CompactCount
import Second.Frames.CompactProducts

/-! The first-power Hilbert--Schmidt trace, with the reciprocal column
mass divided at a fixed ratio to the cutoff. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem coprime30_eq (U : ℕ) : coprime30Range U=coprimeRange base30 U := by
  ext n
  simp only [coprime30Range,coprimeRange,mem_filter,mem_Icc]
  rw [show (30:ℕ)=2*(3*5) by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  simp only [base30,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hn,h2,h3,h5⟩
    refine ⟨hn,?_⟩
    intro p hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.prime_two.coprime_iff_not_dvd.mp h2.symm
    · exact Nat.prime_three.coprime_iff_not_dvd.mp h3.symm
    · exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp h5.symm
  · rintro ⟨hn,h⟩
    exact ⟨hn,(Nat.prime_two.coprime_iff_not_dvd.mpr (h 2 (by simp))).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr (h 3 (by simp))).symm,
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (h 5 (by simp))).symm⟩

theorem H30_upper_nat (U : ℕ) (hU : 16000000≤U) :
    coprimeH base30 U≤(4/15)*(log U+2.3) := by
  have hu : (16000000:ℝ)≤U := by exact_mod_cast hU
  have hh:=(abs_le.mp (H30_approx (x:=(U:ℝ)) (by linarith : (30:ℝ)≤U))).2
  rw [Nat.floor_natCast] at hh
  have hfee : (16:ℝ)/U≤0.01 := (div_le_iff₀ (by linarith : 0<(U:ℝ))).mpr (by linarith)
  linarith only [hh,hfee,gamma30_bounds.2]

theorem H30_tail2000 (U : ℕ) (hU : 16000000≤U) :
    coprimeH base30 U-coprimeH base30 (U/2000)≤(4/15)*8.01 := by
  have hu : (16000000:ℝ)≤U := by exact_mod_cast hU
  have hu' : 0<(U:ℝ) := by linarith
  have h₁:=(abs_le.mp (H30_approx (x:=(U:ℝ)) (by linarith : (30:ℝ)≤U))).2
  have h₂:=(abs_le.mp (H30_approx (x:=(U:ℝ)/2000) (by linarith : (30:ℝ)≤(U:ℝ)/2000))).1
  rw [Nat.floor_natCast] at h₁
  rw [show ((2000:ℝ))=((2000:ℕ):ℝ) by norm_num,floor_div_nat (U:ℝ) hu'.le (by decide),Nat.floor_natCast,
    log_div hu'.ne' (by norm_num),div_div_eq_mul_div] at h₂
  have hlog:=log_le_log (by norm_num : (0:ℝ)<2000) (by norm_num : (2000:ℝ)≤2^11)
  rw [log_pow] at hlog
  have hlog' : log (2000:ℝ)≤7.625 := by norm_num at hlog; linarith [log_two_lt_d9]
  have hfee : (16:ℝ)/U≤0.000001 := (div_le_iff₀ hu').mpr (by linarith)
  have hfee' : (16*2000:ℝ)/U≤0.002 := (div_le_iff₀ hu').mpr (by linarith)
  linarith only [h₁,h₂,hlog',hfee,hfee']

theorem labels_level_injective {K N U : ℕ} : Set.InjOn level ↑(labels K N U) := by
  intro g hg h hh he
  have hg': (level g).primeFactors=g := Nat.primeFactors_prod (fun p hp=>(prime_mem_label hg hp).1)
  have hh': (level h).primeFactors=h := Nat.primeFactors_prod (fun p hp=>(prime_mem_label hh hp).1)
  exact hg'.symm.trans ((congrArg Nat.primeFactors he).trans hh')

theorem labelH30_upper {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) :
    (∑ g∈labels K N U,1/(level g:ℝ))≤coprimeH base30 U := by
  have hmap : (labels K N U).image level⊆coprime30Range U := by
    intro p hp
    obtain ⟨g,hg,rfl⟩:=mem_image.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨label_level_pos hg,label_level_le hg⟩,label_coprime30 h3 h5 hg⟩
  unfold coprimeH
  rw [←coprime30_eq]
  exact sum_le_sum_of_injOn (f:=fun g=>1/(level g:ℝ)) (g:=fun p : ℕ=>1/(p:ℝ))
    level labels_level_injective hmap (fun _ _=>le_rfl) (fun _ _ _=>by positivity)

theorem labelH30_tail {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) :
    (∑ g∈(labels K N U).filter (fun g=>U<2000*level g),1/(level g:ℝ))≤coprimeH base30 U-coprimeH base30 (U/2000) := by
  let J:=(labels K N U).filter (fun g=>U<2000*level g)
  let T:=coprime30Range U\coprime30Range (U/2000)
  have hmap : J.image level⊆T := by
    intro p hp
    obtain ⟨g,hg,rfl⟩:=mem_image.mp hp
    obtain ⟨hg',hcap⟩:=mem_filter.mp hg
    have hh : U/2000<level g := (Nat.div_lt_iff_lt_mul (by decide : 0<2000)).mpr (by simpa [mul_comm] using hcap)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨label_level_pos hg',label_level_le hg'⟩,
      label_coprime30 h3 h5 hg'⟩,?_⟩
    intro h
    exact (Nat.not_le_of_gt hh) (mem_Icc.mp (mem_filter.mp h).1).2
  have hinj : Set.InjOn level ↑J:=labels_level_injective.mono (by exact_mod_cast filter_subset (fun g=>U<2000*level g) (labels K N U))
  have h:=sum_le_sum_of_injOn (f:=fun g=>1/(level g:ℝ)) (g:=fun p : ℕ=>1/(p:ℝ))
    level hinj hmap (fun _ _=>le_rfl) (fun _ _ _=>by positivity)
  refine h.trans_eq ?_
  unfold T coprimeH
  rw [←coprime30_eq,←coprime30_eq]
  have hsub : coprime30Range (U/2000)⊆coprime30Range U := by
    intro p hp
    obtain ⟨hp',hc⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp').1,(mem_Icc.mp hp').2.trans (Nat.div_le_self _ _)⟩,hc⟩
  have hh:=sum_sdiff hsub (f:=fun p : ℕ=>1/(p:ℝ))
  linarith only [hh]
theorem compactHS_first {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 16000000≤U)
    (hinner : ∀ g∈labels K N U,innerMassPow 1 K N U g≤(4/15)*1.14+2*√((level g:ℝ)/U))
    (hglobal : ∀ g∈labels K N U,innerMassPow 1 K N U g≤1.14) :
    (∑ d∈labels K N U,∑ e∈labels K N U,
      ((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2)≤
    (4/15)*((0.36:ℝ)^2*(log U+2.3)+8.01*1.14^2) := by
  let J:=labels K N U
  have hU' : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have hentry (g : Finset ℕ) (hg : g∈J) : (innerMassPow 1 K N U g)^2/(level g:ℝ)^1≤
      0.36^2*(1/(level g:ℝ))+(if U<2000*level g then 1.14^2*(1/(level g:ℝ)) else 0) := by
    have hg' : 0<(level g:ℝ) := by exact_mod_cast label_level_pos hg
    rw [pow_one]
    by_cases hc : 2000*level g≤U
    · rw [ite_eq_right (not_lt_of_ge hc),add_zero,←div_eq_mul_one_div]
      apply div_le_div_of_nonneg_right _ hg'.le
      have hh : (level g:ℝ)/U≤1/2000 := by
        rw [div_le_iff₀ hU']
        have h : (2000:ℝ)*level g≤U := by exact_mod_cast hc
        linarith
      have hs : √((level g:ℝ)/U)≤0.023 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
      exact pow_le_pow_left₀ (innerMassPow_nonneg 1 K N U g) ((hinner g hg).trans (by linarith)) 2
    · rw [ite_eq_left (lt_of_not_ge hc)]
      have h:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (innerMassPow_nonneg 1 K N U g) (hglobal g hg) 2) hg'.le
      have h' : (innerMassPow 1 K N U g)^2/(level g:ℝ)≤1.14^2*(1/(level g:ℝ)) :=
        h.trans_eq (div_eq_mul_one_div _ _)
      exact h'.trans (le_add_of_nonneg_left (by positivity : 0≤(0.36:ℝ)^2*(1/(level g:ℝ))))
  have h:=HS_trace_pow 1 (K:=K) (N:=N) (U:=U) (by omega : 0<U)
  simp only [pow_one] at h
  refine h.trans ((sum_le_sum (fun g hg=>by simpa only [pow_one] using hentry g hg)).trans ?_)
  rw [sum_add_distrib,←mul_sum,←sum_filter,←mul_sum]
  have h1:= (labelH30_upper h3 h5 (U:=U) (N:=N)).trans (H30_upper_nat U hU)
  have h2:= (labelH30_tail h3 h5 (U:=U) (N:=N)).trans (H30_tail2000 U hU)
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (0.36:ℝ)),mul_le_mul_of_nonneg_left h2 (sq_nonneg (1.14:ℝ))]

end
end Second.Frames


