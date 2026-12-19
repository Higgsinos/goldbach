import SpectralChen.Transfer.GlobalResolventMiddleReplay
import SpectralChen.Transfer.GlobalResolventMiddleCert

noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)
variable {z : OpeningGroup}

private theorem credit (H u : ℕ) : (H:ℝ) - 2*u ≤ ↑(H-2*u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-2*u:ℕ) + 2*u := by exact_mod_cast (show H ≤ H-2*u + 2*u by omega)
  linarith

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : valid z = true) (h : certificate z = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (initial z false)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => primePrice (1/z.K) ↑(z.H-2*u:ℕ)
  have hp : Ready z false (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,OpeningGroup.cap_le false,(z.seed_val false).symm.le,
      prime_seed hc hr,fun _ => major_prime _ _,?_⟩
    intro K I A k he' ha hk u hu
    have hm := B.price G he' ha htime hr le_rfl
      (show log I.prod ≤ k*(1/(z.K:ℝ)) by linarith only [hu,Nat.cast_nonneg (α:=ℝ) u]) hk
    apply hm.trans
    unfold raw ps primePrice
    have hη : 0 ≤ eta := by unfold eta; norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [hu,credit z.H u]) hη) le_rfl) (by positivity))
      (exp_pos _).le
  exact hp.replay_ok he (head_ok h false).1

theorem reflected_initial (hv : valid z = true) (h : certificate z = true)
    (hs : Input c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) :=
by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => productPrice (1/z.K) z.H ↑(z.H-2*u:ℕ)
    (val z.W) (z.G/z.d) (val z.m)
  have hp : Ready z true (fast z.K z.n) (slow z.K z.n) (reflectedSample c N P key C)
      (M/0.2814) t 1.007 (13*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [r.time,r.within,r.height],hc.odd,
      hc.cap_bound,by norm_num,OpeningGroup.cap_le true,(z.seed_val true).symm.le,
      hs.product_seed r.height,?_,?_⟩
    · intro u
      obtain ⟨hm,hd,hW,hb,_⟩ := valid_spec z hv
      have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
        have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
        have := positive
        unfold val
        field_simp
        exact hw
      exact major_product _ _ _ hm le_rfl hW' hd le_rfl hb
    · intro K I A k he' ha hk u hu
      exact hs.bound r he' ha hk (u:=↑(z.H-2*u:ℕ)) (by linarith only [hu,credit z.H u])
  exact hp.replay_ok he (head_ok h true).1

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.all_checked
#print axioms SpectralChen.Resolvent.Finite.Middle.prime_initial
#print axioms SpectralChen.Resolvent.Finite.Middle.reflected_initial
