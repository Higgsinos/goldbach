import Second.Frames.MiddlePrincipalGridRead

/-! The final positive principal integral is charged using the same short
prime mass bound as the short Parseval estimate. Its error is rounded in
the direction of an upper price. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 1500000
open SignedReflection.Reciprocal.Window
open SignedReflection.Reciprocal.Window.Fast
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite (lower prec inverse_bound)

def windowMassRat (b : ℚ) := 1/6-79/(630*b)
def smallCostRat (y : ℕ) :=
  (1.42:ℚ)*1.32/(aRat y)*(prec:ℚ)/lower (y-2) 256

def principalFeeInt (h z y sigma : ℕ) :=
  ratUpper (3*bRat h/2*(windowMassRat (bRat h)*(kernelPriceInt h z y:ℚ)/Fast.D+
    smallCostRat y*(sigma:ℚ)/Fast.D))

theorem windowMassRat_cast (b : ℚ) : (windowMassRat b:ℝ)=windowMass (b:ℝ) := by
  unfold windowMassRat windowMass
  push_cast
  ring

theorem smallCostRat_read {d : Cell} {h z y : ℕ} (f : Fits d h z y) (g : Tiny h z y)
    (hl : 0<lower (y-2) 256) : Small.cost (d.Y-d.h)≤(smallCostRat y:ℝ) := by
  have hA0 :=g.toCore.r_low f
  rw [g.toCore.r_eq f] at hA0
  let A:=d.Y-d.h
  have hA : 0<A := by linarith
  have hy : 2≤y := by have h:=g.toCore.hy; omega
  have hAe : ((y-2:ℕ):ℝ)/256=A/2 := by
    change ((y-2:ℕ):ℝ)/256=(d.Y-d.h)/2
    rw [Nat.cast_sub hy,f.hy,f.hh]
    ring
  have h := inverse_bound (a:=y-2) (b:=256) (x:=prec) (y:=lower (y-2) 256) (by decide) (by rw [Nat.mul_comm])
  norm_num only [Nat.cast_ofNat] at h
  rw [hAe] at h
  have hdec : exp (-A/2)≤(prec:ℝ)/lower (y-2) 256 := by
    apply (le_div_iff₀ (by exact_mod_cast hl : (0:ℝ)<lower (y-2) 256)).mpr
    simpa [neg_div,mul_comm] using h
  have hs : √(exp A)=exp (A/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
    rw [sq_sqrt (exp_pos _).le,pow_two,←exp_add,show A/2+A/2=A by ring]
  unfold smallCostRat Small.cost loss
  push_cast
  rw [aRat_cast f,hs]
  change 1.32/(A*exp (A/2))*1.42≤1.42*1.32/A*(prec:ℝ)/lower (y-2) 256
  have he : 1.32/(A*exp (A/2))*1.42=(1.42*1.32/A)*exp (-A/2) := by rw [neg_div,exp_neg]; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hdec (by positivity : 0≤1.42*1.32/A)).trans_eq ?_
  ring

theorem principalFeeInt_read {d : Cell} {h z y N sigma : ℕ} (f : Fits d h z y) (g : Tiny h z y)
    (G : GRH) (hN : 0<N) (hL : log N≤d.b) (hl : 0<lower (y-2) 256)
    (hσ : (∑ q∈d.short N,1/(q:ℝ))≤(sigma:ℝ)/Fast.D) :
    d.L N (fun _=>1)≤(N:ℝ)/6*((principalFeeInt h z y sigma:ℝ)/Fast.D) := by
  let A:=d.Y-d.h
  have ha:=g.toCore.r_low f
  rw [g.toCore.r_eq f] at ha
  have hb:=g.toCore.hi f
  have htop : d.b-2*A-d.Z≤A := by dsimp [A]; rw [←g.toCore.r_eq f]; linarith only [g.toCore.top f]
  have hM :=kernelPriceInt_read f g (N:=N) G
  have hmain :=middle_principal_mass d G hN hb f.hh rfl ha hL htop hM hσ
  have hcost:=smallCostRat_read f g hl
  have hfinal := ratUpper_read (3*bRat h/2*(windowMassRat (bRat h)*(kernelPriceInt h z y:ℚ)/Fast.D+
    smallCostRat y*(sigma:ℚ)/Fast.D))
  push_cast at hfinal
  rw [windowMassRat_cast,bRat_cast f,mul_div_assoc (windowMass d.b),mul_div_assoc (smallCostRat y:ℝ)] at hfinal
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by have:=d.bpos; positivity)).trans hfinal
  exact mul_le_mul_of_nonneg_right hcost (by positivity)

end
end Second.Frames





