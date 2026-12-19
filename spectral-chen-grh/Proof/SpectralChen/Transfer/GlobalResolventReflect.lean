import SpectralChen.Transfer.GlobalResolventPrimeCap
import SpectralChen.Reflection.GlobalOrderedEndpoint

noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset

def killed (u : ℕ) (ω : Outcome) (p : ℕ) : ℝ := if p ∣ u then 0 else ω p

def conditional (P : List ℕ) (u : ℕ) : Average where
  toFun f := independent P (fun ω => f (killed u ω))
  map_add' := by
    intro f h
    exact (independent P).map_add (fun ω => f (killed u ω)) (fun ω => h (killed u ω))
  map_smul' := by
    intro c f
    exact (independent P).map_smul c (fun ω => f (killed u ω))

def reflection (c : Cell) (N : ℕ) : Average :=
  weightedRows N (c.sample N) prod (fun a => c.density N a / ((N:ℝ)/6))

def reflectedRef (c : Cell) (N : ℕ) (P : List ℕ) : Average :=
  ∑ a ∈ c.sample N, (c.density N a / ((N:ℝ)/6)) • conditional (P ++ seven) (prod a)

def reflectedSample (c : Cell) (N : ℕ) (P : List ℕ) (key C : ℝ) : Sample :=
  ⟨N,1,true,key,C,reflection c N,reflectedRef c N P,P⟩

variable {c : Cell} {N u : ℕ} {P I J A : List ℕ}

theorem killed_hit {p : ℕ} (hp : p.Prime) (N u : ℕ) (ω : Outcome) :
    hit N p (killed u ω) = hit (N*u) p ω := by
  simp [hit,killed,hp.dvd_mul]
  split_ifs <;> simp_all

theorem killed_mask (hp : ∀ p ∈ I, Nat.Prime p) (N u : ℕ) (ω : Outcome) :
    prefixMask N I (killed u ω) = prefixMask (N*u) I ω := by
  induction I with
  | nil => rfl
  | cons p I ih =>
    rw [prefixMask,prefixMask,SignedStep.extend,SignedStep.extend,
      killed_hit (hp p List.mem_cons_self),ih fun a h => hp a (List.mem_cons_of_mem p h)]

theorem conditional_bound (hnd : (J ++ I).Nodup)
    (hpr : ∀ p ∈ J ++ I, Nat.Prime p ∧ 3 ≤ p) (hA : A.Sublist J) :
    0 ≤ conditional (J ++ I) u (fun ω => prefixMask N I ω * bits N A ω) ∧
    conditional (J ++ I) u (fun ω => prefixMask N I ω * bits N A ω) ≤
      prob (N*u) I * (A.map g).prod := by
  have hp (p : ℕ) (h : p ∈ I) := hpr p (by simp [h])
  have ha (p : ℕ) (h : p ∈ A) := hpr p (by simp [hA.subset h])
  have hbits (ω : Outcome) : bits N A (killed u ω) = bits (N*u) A ω := by
    unfold bits
    congr 1
    exact List.map_congr_left fun p h => killed_hit (ha p h).1 N u ω
  have he : conditional (J ++ I) u (fun ω => prefixMask N I ω * bits N A ω) =
      independent (J ++ I) (fun ω => prefixMask (N*u) I ω * bits (N*u) A ω) := by
    simp only [conditional,LinearMap.coe_mk,AddHom.coe_mk,
      killed_mask (fun p h => (hp p h).1),hbits]
  have hg := (g_product_pos (A:=A) (fun p h => (ha p h).2)).le
  have hm := prob_range (N:=N*u) (hnd.sublist (List.sublist_append_right J I))
    (fun p h => (hp p h).2)
  have hnn := mul_nonneg (hm.2.2.le.trans hm.1) hg
  rw [he]
  by_cases hd : ∀ p ∈ A, ¬ p ∣ N*u
  · rw [mixed_hits hnd hA hd]
    exact ⟨hnn,le_rfl⟩
  push Not at hd
  obtain ⟨p,hp',hd⟩ := hd
  have hz : (fun ω => prefixMask (N*u) I ω * bits (N*u) A ω) = 0 := by
    funext ω
    have hz : bits (N*u) A ω = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨p,hp',ite_eq_left hd⟩
    simp [hz]
  rw [hz,map_zero]
  exact ⟨le_rfl,hnn⟩

theorem reflection_eq (f : Outcome → ℝ) :
    reflection c N f = c.L N (fun u => f (residue N u)) / ((N:ℝ)/6) := by
  unfold reflection
  rw [Cell.L,Finset.sum_div]
  simp only [weightedRows,LinearMap.coe_mk,AddHom.coe_mk,div_mul_eq_mul_div]

theorem residue_nonnegative (N u : ℕ) (I J : List ℕ) :
    0 ≤ Sample.mixed N I J (residue N u) := by
  unfold Sample.mixed
  refine mul_nonneg ?_ ?_
  · generalize I ++ seven = R
    induction R with
    | nil => exact zero_le_one
    | cons p R ih =>
      rw [prefixMask,SignedStep.extend]
      apply mul_nonneg ih
      unfold hit residue
      split_ifs <;> norm_num
  · unfold bits
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    unfold hit residue
    split_ifs <;> norm_num


theorem lattice_count (hJ : 0 < J.prod) (N : ℕ) :
    (((range N).filter (fun u => J.prod ∣ N-u)).card:ℝ) ≤ (N:ℝ)/J.prod := by
  let s := (range N).filter (fun u => J.prod ∣ N-u)
  have hs : s.card ≤ (Icc 1 (N/J.prod)).card := by
    refine card_le_card_of_injOn (fun u => (N-u)/J.prod) ?_ ?_
    · intro t ht
      have ht' := mem_range.mp (mem_filter.mp ht).1
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hJ).mpr (by
        simpa using Nat.le_of_dvd (by omega : 0 < N-t) (mem_filter.mp ht).2),
        Nat.div_le_div_right (Nat.sub_le _ _)⟩
    · intro t ht u hu h
      have ht' := mem_range.mp (mem_filter.mp ht).1
      have hu' := mem_range.mp (mem_filter.mp hu).1
      have h' := congrArg (fun x => J.prod*x) h
      change J.prod*((N-t)/J.prod) = J.prod*((N-u)/J.prod) at h'
      rw [Nat.mul_div_cancel' (mem_filter.mp ht).2,Nat.mul_div_cancel' (mem_filter.mp hu).2] at h'
      omega
  have hd : s.card ≤ N / J.prod := by simpa using hs
  exact (Nat.cast_le.mpr hd).trans Nat.cast_div_le

theorem reflection_mixed (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : c.b = log N) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (Sample.mixed N I J) ∧
    reflection c N (Sample.mixed N I J) ≤ 9*log N * 0.2814 * (J.map g).prod := by
  rw [reflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.density_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => Sample.mixed N I J (residue N u)
  have hk := c.lattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.latticeSum N c.z F ≤ (N:ℝ)/J.prod * (1/4) := by
    unfold Cell.latticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (1:ℝ)/4 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' : Cell.w ((u:ℝ)/N) ≤ 1/4 := by
          unfold Cell.w
          split <;> nlinarith [sq_nonneg ((u:ℝ)/N-1/2)]
        dsimp only [F,Sample.mixed,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num <;> exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (1:ℝ)/4 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  rw [hb]
  have hG := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  norm_num only [Nat.cast_ofNat]
  field_simp
  nlinarith only [hℓ,mul_le_mul_of_nonneg_left hG hℓ]
