import SpectralChen.Reflection.GlobalOrderedLowerPrice
/-! T5 for every row of the two packet grids, and its T9 consequence. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real SignedReflection.Targets SpectralChen.Intervals.Fourier
set_option maxHeartbeats 2400000

variable {c : Cell} {p : Row}

theorem verified_price {w : Quote} (hm : Matches c p) (hg : good p w) :
    15.2 ≤ c.lo ∧ c.Y ≤ c.U ∧ 23 ≤ c.hi ∧ c.hi ≤ 1.58*c.lo ∧
    ∃ L, Price c.lo c.hi ((w.m:ℝ)/1000000) ((w.a:ℝ)/1000000) ((w.b:ℝ)/1000000) L := by
  obtain ⟨hy₀,hu₁,hv₁,hh₁,hr₁,hr₂,hm₁,hm₂,ha₁,hb,ha,hshape⟩ := hg
  replace hy₀ := (Nat.cast_le (α:=ℝ)).mpr hy₀
  replace hu₁ := (Nat.cast_le (α:=ℝ)).mpr hu₁
  replace hv₁ := (Nat.cast_le (α:=ℝ)).mpr hv₁
  replace hh₁ := (Nat.cast_le (α:=ℝ)).mpr hh₁
  replace hr₁ := (Nat.cast_le (α:=ℝ)).mpr hr₁
  replace hr₂ := (Nat.cast_le (α:=ℝ)).mpr hr₂
  replace hm₁ := (Nat.cast_le (α:=ℝ)).mpr hm₁
  replace hm₂ := (Nat.cast_le (α:=ℝ)).mpr hm₂
  replace ha₁ := (Nat.cast_le (α:=ℝ)).mpr ha₁
  replace hb := (Nat.cast_le (α:=ℝ)).mpr hb
  replace ha := (Nat.cast_le (α:=ℝ)).mpr ha
  push_cast at hy₀ hu₁ hv₁ hh₁ hr₁ hr₂ hm₁ hm₂ ha₁ hb ha
  obtain ⟨hh,hb₀,hy,hz⟩ := hm
  have hu : 15.2 ≤ c.lo := by rw [Cell.lo,hy,hh]; linarith only [hy₀]
  have hu₀ : 0 < c.lo := by linarith only [hu]
  have hU : c.Y ≤ c.U := by rw [Cell.U,hb₀,hz,hy]; linarith only [hu₁]
  have hv : 23 ≤ c.hi := by rw [Cell.hi,Cell.U,hb₀,hz,hy,hh]; linarith only [hv₁]
  have hh' : 2/c.lo ≤ (w.h:ℝ)/1000000 := by
    rw [div_le_iff₀ hu₀,Cell.lo,hy,hh]
    linarith only [hh₁]
  have hr : c.hi ≤ (w.r:ℝ)/1000000*c.lo := by
    rw [Cell.hi,Cell.U,hb₀,hz,hy,hh,Cell.lo,hy,hh]
    linarith only [hr₁]
  obtain ⟨L,hL⟩ := choose hshape hh'
  refine ⟨hu,hU,hv,?_,L,Middle.ratio_le hu₀ (by linarith only [hv]) hr ?_,?_,?_,by positivity,
    by linarith only [hb],by linarith only [ha],hL⟩
  · exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [hr₂]) hu₀.le)
  · linarith only [hm₁]
  · linarith only [hm₂]
  linarith only [ha₁,pow_le_pow_left₀ (by positivity) hh' 2]

theorem table_T5 (g : GRH) (hp : p ∈ rows) (hm : Matches c p) (d : ℕ) :
    c.T5 d (J (quote p)) 0.961 := by
  have h := of_decide_eq_true (List.all_eq_true.mp checked.2 p hp)
  obtain ⟨hu,hU,hv,hr,L,hL⟩ := verified_price hm h
  exact c.lower_T5 g hm.1 hu hU hv hr hL (by unfold J; linarith only) le_rfl d

theorem table_F1 (g : GRH) (hp : p ∈ rows) (hm : Matches c p)
    {N d : ℕ} {D : ℝ} (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    (hd : d ∣ Cell.P D) (hc : N.Coprime d) :
    |c.L N (Cell.residue N d) - c.L N (Cell.reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) * c.cost N d *
        Moment.price (0.961+J (quote p)*log d) (J (quote p)) :=
  c.F1_modulus (J:=J (quote p)) (B₁:=0.961) hn hz hD hY hd hc (by unfold J; positivity) (by norm_num)
    (table_T5 g hp hm d)

end SpectralChen.Intervals.Rows.Ordered.Lower
