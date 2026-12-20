import Second.Frames.Count30
import Second.Frames.HSTracePower

/-! Weighted enumeration of the column multiples in the genuine coprime
residue classes modulo thirty. Both first and second trace powers use the
same injection given by removing the selected radical. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def columnMultiples (K N U : ℕ) (g r : Finset ℕ) : Finset (Finset ℕ) :=
  (labels K N U).filter (fun j=> level g*level j≤U ∧ r⊆j)

theorem label_coprime30 {K N U : ℕ} {d : Finset ℕ} (h3 : 3∣K) (h5 : 5∣K)
    (hd : d∈labels K N U) : (level d).Coprime 30 := by
  unfold level
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  have hpr := prime_mem_label hd hp
  apply hpr.1.coprime_iff_not_dvd.mpr
  intro hdiv
  rw [show (30:ℕ)=2*(3*5) by decide,hpr.1.dvd_mul,hpr.1.dvd_mul] at hdiv
  rcases hdiv with h|h|h
  · have h2 := (Nat.prime_dvd_prime_iff_eq hpr.1 Nat.prime_two).mp h
    omega
  · have h3' := (Nat.prime_dvd_prime_iff_eq hpr.1 Nat.prime_three).mp h
    subst p
    exact hpr.2.2.1 (dvd_mul_of_dvd_left h3 N)
  · have h5' := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 5)).mp h
    subst p
    exact hpr.2.2.1 (dvd_mul_of_dvd_left h5 N)

theorem column_multiples30 {K N U : ℕ} {g r : Finset ℕ}
    (h3 : 3∣K) (h5 : 5∣K) (hg : g∈labels K N U) (hr : r∈labels K N U) :
    let x := (U:ℝ)/(level g*level r)
    ((columnMultiples K N U g r).card:ℝ)≤(4/15)*x+1 ∧
    (∑ j∈columnMultiples K N U g r,(level j:ℝ))≤(level r:ℝ)*((2/15)*x^2+(12/5)*x) := by
  let S:=columnMultiples K N U g r
  let F (j : Finset ℕ):=level (j\r)
  let x := (U:ℝ)/(level g*level r)
  have hprod (j : Finset ℕ) (hj : j∈S) : level r*F j=level j := by
    obtain ⟨hj',hcap,hsub⟩:=mem_filter.mp hj
    unfold F
    rw [←disjoint_level,union_sdiff_of_subset hsub]
    exact disjoint_left.mpr (by simp +contextual)
  have hinj : Set.InjOn F ↑S := by
    intro j hj j' hj' he
    obtain ⟨hj₁,_,hj₂⟩:=mem_filter.mp hj
    obtain ⟨hj₁',_,hj₂'⟩:=mem_filter.mp hj'
    have hp : (level (j\r)).primeFactors=j\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁ (sdiff_subset hp)).1)
    have hp' : (level (j'\r)).primeFactors=j'\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁' (sdiff_subset hp)).1)
    change level (j\r)=level (j'\r) at he
    have hsd := hp.symm.trans ((congrArg Nat.primeFactors he).trans hp')
    rw [←union_sdiff_of_subset hj₂,hsd,union_sdiff_of_subset hj₂']
  have hmap : S.image F⊆coprime30Range (U/(level g*level r)) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hp
    obtain ⟨hj',hcap,hsub⟩:=mem_filter.mp hj
    have hpos := label_level_pos (labels_of_subset hj' (sdiff_subset : j\r⊆j))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,?_⟩,label_coprime30 h3 h5 (labels_of_subset hj' sdiff_subset)⟩
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (label_level_pos hg) (label_level_pos hr))).mpr
    rw [show F j*(level g*level r)=level g*(level r*F j) by ring,hprod j hj]
    exact hcap
  have hg' : (0:ℝ)<level g := by exact_mod_cast label_level_pos hg
  have hr' : (0:ℝ)<level r := by exact_mod_cast label_level_pos hr
  have hdiv : ((U/(level g*level r):ℕ):ℝ)≤x := by
    unfold x
    apply (le_div_iff₀ (mul_pos hg' hr')).mpr
    exact_mod_cast Nat.div_mul_le_self U (level g*level r)
  have hdiv0 : 0≤x := by unfold x; positivity
  constructor
  · have hh := card_le_card_of_injOn F (fun j hj=>hmap (mem_image_of_mem F hj)) hinj
    have hc : (S.card:ℝ)≤(coprime30Range (U/(level g*level r))).card := by exact_mod_cast hh
    refine hc.trans ((coprime30Range_count _).trans ?_)
    linarith
  · have hh := sum_le_sum_of_injOn (f:=fun j=> (level j:ℝ))
      (g:=fun m : ℕ=>(level r:ℝ)*m) F hinj hmap (fun j hj=>by
        exact_mod_cast (hprod j hj).symm.le) (fun _ _ _=>by positivity)
    rw [←mul_sum] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ((coprime30Range_weighted _).trans ?_) hr'.le)
    have hsq:=pow_le_pow_left₀ (show (0:ℝ)≤((U/(level g*level r):ℕ):ℝ) by positivity) hdiv 2
    nlinarith only [hdiv,hsq]

end
end Second.Frames

