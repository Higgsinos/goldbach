import SpectralChen.FixedShift

/-!
# Exact separation at a cell endpoint
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real DirichletCharacter
open scoped ComplexConjugate Classical
variable {N K d e r : ℕ}

def lo (N e : ℕ) := (N-1)/(4*e)
def hi (N e : ℕ) := (3*N)/(4*e)

theorem window_iff (hN : 0 < N) (he : 0 < e) (u : ℕ) :
    u ∈ Ioc (lo N e) (hi N e) ↔ inMiddle N (e*u) := by
  rw [mem_Ioc, lo, hi, Nat.div_lt_iff_lt_mul (by positivity),
    Nat.le_div_iff_mul_le (by positivity), inMiddle, show u*(4*e) = 4*(e*u) by ring]
  omega

theorem window_sum [NeZero N] (χ : DirichletCharacter ℂ N)
    (hd : 0 < d) (hdN : d.Coprime N) (he : 0 < e) (hc : d*K ≤ e*(K+1))
    (hk : 4 ≤ K) :
    (∑ x ∈ rows N with d ∣ x ∧ inMiddle N (e*(x/d)), χ x) =
      χ d * ∑ u ∈ Ioc (lo N e) (hi N e) with u.Coprime N, χ u := by
  have hN := NeZero.pos N
  rw [mul_sum]
  symm
  apply sum_bij (fun u _ => d*u)
  · intro u hu
    obtain ⟨hw,huN⟩ := mem_filter.mp hu
    have hpos : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1
    have hp := (window_iff hN he u).mp hw
    have hh : d*u*K ≤ e*u*(K+1) := by
      rw [mul_right_comm d u, mul_right_comm e u]
      exact Nat.mul_le_mul_right _ hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.mul_pos hd hpos,moved_inside hk hN hp.2 hh⟩,hdN.mul_left huN⟩,
      dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ hd]; exact hp⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro x hx
    obtain ⟨hx,hv,hw⟩ := mem_filter.mp hx
    have hu : (x/d).Coprime N := (mem_filter.mp hx).2.of_dvd_left (Nat.div_dvd_of_dvd hv)
    exact ⟨x/d, mem_filter.mpr ⟨(window_iff hN he _).mpr hw, hu⟩, Nat.mul_div_cancel' hv⟩
  · intro u _
    rw [Nat.cast_mul, map_mul]

def component (b : Band) (N K : ℕ) (i : ℕ × ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :=
  separatedTerm (cell (b.mods N) K i) (fun d => (b.cf N d:ℂ)) N
    (lo N (anchor (b.mods N) K i)) (hi N (anchor (b.mods N) K i)) χ

theorem moved_transform [NeZero N] (b : Band) (hk : 4 ≤ K) (χ : DirichletCharacter ℂ N) :
    conj (unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ) =
      ∑ i ∈ cells (b.mods N) K, component b N K i χ := by
  let S := b.mods N
  let F (d : ℕ) := (b.cf N d : ℂ) *
    ∑ x ∈ rows N with d ∣ x ∧ inMiddle N (refPoint S K d*(x/d)), χ x
  calc
    _ = ∑ d ∈ S, F d := by
      simp only [unitTransform, movedRow, map_sum, map_mul, Complex.conj_ofReal,
        starRingEnd_self_apply, Complex.ofReal_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      unfold F
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g:=cellKey K) (t:=cells S K)
        (fun d hd => mem_image_of_mem _ hd)]
      refine sum_congr rfl fun i hi' => ?_
      let e := anchor S K i
      have he := mem_filter.mp (anchor_mem hi')
      have he' : 0 < e := (Band.mem.mp he.1).1.1
      unfold component separatedTerm twisted
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hd,hdi⟩ := mem_filter.mp hd
      obtain ⟨⟨h₁,_⟩,_,hc,_⟩ := Band.mem.mp hd
      have hclose := cell_close he' (hdi.trans he.2.symm)
      unfold F refPoint
      rw [hdi, window_sum χ h₁ hc he' hclose hk, mul_assoc]

theorem component_induced (b : Band) (i : ℕ × ℕ) (hd : r ∣ N) (χ : DirichletCharacter ℂ r) :
    component b N K i (changeLevel hd χ) = component b N K i χ := by
  have h (d : ℕ) (hc : d.Coprime N) : changeLevel hd χ d = χ d := by
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
    have he := changeLevel_eq_cast_of_dvd χ hd hu.unit
    rwa [IsUnit.unit_spec, ZMod.cast_natCast hd] at he
  unfold component separatedTerm twisted
  congr 1
  · refine sum_congr rfl fun d hd' => ?_
    rw [h d (Band.mem.mp (mem_filter.mp hd').1).2.2.1]
  · exact sum_congr rfl fun d hd' => h d (mem_filter.mp hd').2

end SpectralChen.LargeSieve