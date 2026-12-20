import Second.Frames.MiddleExactTicket

/-! Real meaning of the elementary directed rational functions in the
finite grouped price. A root rounding is verified using the integer
square-root inequality and a lower exponential using the checked squarings. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)

theorem E_read {a b : ℕ} (hb : 0<b) (h : 0<lower a b) :
    exp (-((a:ℝ)/b))≤(E a b:ℝ) := by
  unfold E
  push_cast
  apply (le_div_iff₀ (by exact_mod_cast h : (0:ℝ)<lower a b)).mpr
  rw [mul_comm]
  exact inverse_bound hb (by rw [Nat.mul_comm])

theorem E_nonneg (a b : ℕ) : 0≤(E a b:ℝ) := by unfold E;push_cast;positivity

theorem rootUp_read {x : ℚ} (hx : 0≤(x:ℝ)) : √(x:ℝ)≤(rootUp x:ℝ) := by
  let n:=⌊x*(middleScale:ℚ)^2⌋₊
  let s:=Nat.sqrt n
  have hn : x*(middleScale:ℚ)^2<(n:ℚ)+1 := Nat.lt_floor_add_one _
  have hs : n<(s+1)^2 := Nat.lt_succ_sqrt' _
  have hn' : (x:ℝ)*(middleScale:ℝ)^2<(n:ℝ)+1 := by exact_mod_cast hn
  have hs' : (n:ℝ)+1≤((s+1:ℕ):ℝ)^2 := by exact_mod_cast hs
  have h0 : (0:ℝ) < middleScale := by norm_num
  have hsq : (x:ℝ)≤(((s+1:ℕ):ℝ)/middleScale)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos h0)]
    linarith only [hn',hs']
  unfold rootUp
  push_cast
  change √(x:ℝ)≤((s:ℝ)+1)/middleScale
  rw [Nat.cast_add,Nat.cast_one] at hsq
  exact (sqrt_le_iff).mpr ⟨by positivity,hsq⟩

theorem divisorRat_cast (omit7 : Bool) (t : ℕ) :
    (divisorRat omit7 t:ℝ)=∏ p∈divisorCut omit7 t,lossLocal p := by
  unfold divisorRat lossLocal
  push_cast
  rfl

theorem band_beta_eq (k : Fin 3) : ((middleConstantsRat k).2.1:ℝ)=(middleConstantsAt k).beta := by
  fin_cases k <;> norm_num [middleConstantsRat,middleConstantsAt,MiddleConstants.low,MiddleConstants.middle,MiddleConstants.high]

theorem delta_read (r : ExactMiddleRow) {rs : List PrefixTicket} (hp : ∀ t∈rs,t.valid)
    {N : ℕ} (c : SpectralChen.Intervals.Rows.Ordered.Cell) (hb : c.b=(r.b:ℝ)) (hY : c.Y=(r.Y:ℝ))
    (hr : r.good rs.toArray) (omit7 : Bool) (h7 : omit7=true→7∣15*N) :
    middleDeltaBound c (r.a:ℝ) (middleConstantsAt r.band) (r.S:ℝ) N r.U≤(r.delta rs.toArray omit7:ℝ) := by
  let blocks:=quotientIndices_read rs.toArray r.blockIndices
  obtain ⟨_,_,_,_,_,_,hAa,_,_,hcov,_,_,_,hE0,hE1,_,_,_,_,_,_,_,_,_,_,_⟩:=hr
  change blocksCover r.U 0 blocks at hcov
  have hv := quotientIndices_valid hp r.blockIndices
  have hM0:=quotientModeMajor_read hcov hv false omit7 r.band
  have hM1:=quotientModeMajor_read hcov hv true omit7 r.band
  have hσ : 0≤(r.S:ℝ) := by unfold S;push_cast;positivity
  have hβ :=(middleConstantsAt_checked r.band).1.2.2.1
  have hmain:=middleDelta_moments c (a:=(r.a:ℝ)) hσ (middleConstantsAt r.band) (middleConstantsAt_checked r.band) (U:=r.U) (N:=N) (omit7:=omit7) h7
  have hx0:=rootUp_read hσ
  have hx1:=rootUp_read (show 0≤((middleConstantsRat r.band).2.1:ℝ) by rwa [band_beta_eq])
  rw [band_beta_eq] at hx1
  have hex0 :=E_read (a:=r.lo) (b:=256) (by decide) hE0
  have hex1 :=E_read (a:=r.lo+2*r.iy-r.hi) (b:=256) (by decide) hE1
  have ha0 : -(r.lo:ℝ)/256= -(r.a:ℝ)/2 := by unfold a;push_cast;ring
  have ha1 : -((r.lo+2*r.iy-r.hi:ℕ):ℝ)/256=(c.b-2*c.Y-(r.a:ℝ))/2 := by
    rw [Nat.cast_sub hAa,hb,hY]
    unfold a b Y
    push_cast
    ring
  norm_num only [Nat.cast_ofNat] at hex0 hex1
  rw [←neg_div,ha0] at hex0
  rw [←neg_div,ha1] at hex1
  unfold delta
  push_cast
  rw [←hb]
  have hnon (half : Bool) : 0≤ ∑ i∈range 3,coeffBlock half (middleConstantsAt r.band) i*quotientTriple (midRealWeight half) omit7 r.U i := by
    apply sum_nonneg
    intro i hi
    apply mul_nonneg (coeffBlock_nonneg _ (middleConstantsAt_checked r.band) half i)
    unfold quotientTriple
    apply sum_nonneg
    intro g hg
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro t ht
    exact mul_nonneg (mul_nonneg (mul_nonneg (midRealWeight_nonneg _ _) (midRealWeight_nonneg _ _)) (midRealWeight_nonneg _ _)) (pow_nonneg (by linarith [log_natCast_nonneg g,log_natCast_nonneg j,log_natCast_nonneg t]) _)
  refine hmain.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by have:=c.bpos;positivity))
  · have hx := hnon false
    exact mul_le_mul (mul_le_mul hx0 hex0 (exp_pos _).le ((sqrt_nonneg _).trans hx0)) hM0 hx (mul_nonneg ((sqrt_nonneg _).trans hx0) (E_nonneg _ _))
  · have hx := hnon true
    exact mul_le_mul (mul_le_mul hx1 hex1 (exp_pos _).le ((sqrt_nonneg _).trans hx1)) hM1 hx (mul_nonneg ((sqrt_nonneg _).trans hx1) (E_nonneg _ _))

end
end Second.Frames.ExactMiddleRow


