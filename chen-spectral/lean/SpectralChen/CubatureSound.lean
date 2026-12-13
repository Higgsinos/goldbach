import SpectralChen.CubatureLeaf
import SpectralChen.CubaturePacking

/-!
# Soundness of the entire tree certificate

Combining two disjoint children only adds their certified costs. The
volume check turns the resulting dominated measure into an equality.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Mesh
open Cubature

def costScale : ℝ := massScale * scale

theorem cost_pos : 0 < costScale := mul_pos mass_pos Spos

def Packed (path : List Plane) (n : ℕ) (q : ℤ) : Prop :=
  0 ≤ q ∧ ∃ μ : Measure Triple, μ ≤ volume.restrict (regionIn path) ∧
    μ univ = ENNReal.ofReal (n / massScale) ∧
    (∫⁻ p, orderedCharge p ∂μ) ≤ ENNReal.ofReal (q / costScale)

theorem packed_leaf {path : List Plane} {v : T} {k j : ℕ}
    (h : v.ok path k j = true) : Packed path v.det (v.det * v.score k j) := by
  obtain ⟨hn,hu⟩ := (cell_bound h).upper
  have hq : 0 ≤ v.score k j := by
    have := (le_div_iff₀ Spos).mp hn
    rw [zero_mul] at this
    exact_mod_cast this
  simp only [T.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨mul_nonneg (Int.natCast_nonneg _) hq, cellLaw v.real,
    cell_pack h.1.1.1.2 h.1.1.1.1 h.1.2,?_,?_⟩
  · rw [cell_eq,smul_apply,smul_eq_mul,
      Measure.map_apply (sampleCell_measurable _) MeasurableSet.univ,preimage_univ,
      measure_univ,mul_one]
  rw [cell_eq,lintegral_smul_measure,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
    costScale,← div_mul_div_comm,ENNReal.ofReal_mul (div_nonneg (by positivity) mass_pos.le)]
  exact mul_le_mul_of_nonneg_left hu bot_le

theorem packed_branch {path : List Plane} {f : Plane} {n m : ℕ} {p q : ℤ}
    (left : Packed (f::path) n p) (right : Packed (f.neg::path) m q) :
    Packed path (n+m) (p+q) := by
  obtain ⟨hp,μ,hμ,mμ,cμ⟩ := left
  obtain ⟨hq,ν,hν,mν,cν⟩ := right
  have hd : Disjoint (regionIn (f::path)) (regionIn (f.neg::path)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hn : 0 < f.neg.real x := hy.1
    rw [Plane.neg_eq] at hn
    exact hx.1.not_ge (neg_pos.mp hn).le
  refine ⟨add_nonneg hp hq,μ+ν,?_,?_,?_⟩
  · refine (add_le_add hμ hν).trans ?_
    rw [← Measure.restrict_union hd (measurable_in (f.neg::path))]
    exact Measure.restrict_mono (union_subset inter_subset_right inter_subset_right) le_rfl
  · rw [add_apply,mμ,mν,Nat.cast_add,add_div,
      ENNReal.ofReal_add (div_nonneg (by positivity) mass_pos.le)
        (div_nonneg (by positivity) mass_pos.le)]
  rw [lintegral_add_measure,Int.cast_add,add_div,
    ENNReal.ofReal_add (div_nonneg (by exact_mod_cast hp) cost_pos.le)
      (div_nonneg (by exact_mod_cast hq) cost_pos.le)]
  exact add_le_add cμ cν

theorem packed {path : List Plane} {t : Tree} (h : t.valid path = true) :
    Packed path t.size t.charge := by
  induction t generalizing path with
  | leaf v k j => exact packed_leaf h
  | branch f a b iha ihb =>
    rw [Tree.valid,Bool.and_eq_true] at h
    exact packed_branch (iha h.1) (ihb h.2)

theorem certified {n : ℕ} {q : ℤ} (h : Chunk [] n q)
    (hs : n / massScale = (1:ℝ)/36) :
    high ≤ q / costScale := by
  obtain ⟨t,ht,rfl,rfl⟩ := h
  obtain ⟨hq,μ,hμ,hm,hc⟩ := packed ht
  have he : volume.restrict (regionIn []) = simplex3.restrict chamber := by
    rw [volume_eq,Measure.restrict_restrict measurable_chamber,regionIn]
  rw [he] at hμ
  have hu : μ univ = (simplex3.restrict chamber) univ := by
    rw [hm,hs,chamber_mass,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 36)]
    norm_num
  let : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  rw [Measure.eq_of_le_of_measure_univ_eq hμ hu,← high_sorted] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by exact_mod_cast hq) cost_pos.le)).mp hc

end SpectralChen.Endpoint.Mesh
