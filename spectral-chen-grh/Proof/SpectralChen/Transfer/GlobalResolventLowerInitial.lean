import SpectralChen.Transfer.GlobalResolventLowerReplay
import SpectralChen.Transfer.GlobalResolventLowerCert

noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)
variable {z : OpeningGroup} {r : ℕ}

private theorem credit (H u : ℕ) : (H:ℝ) - u ≤ ↑(H-u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-u:ℕ) + u := by exact_mod_cast (show H ≤ H-u + u by omega)
  linarith

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : valid z = true) (h : certificate z r = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ segment r)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J (segment r)
      (view z.n 1.0005 (initial z false false r)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => primePrice (1/z.K) ↑(z.H-u:ℕ)
  have hp : Ready z false false (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,cap_le false,(seed_val z false).symm.le,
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
  exact hp.replay_ok he (head_ok (prime_ok h false)).1

theorem marked_initial (hv : valid z = true) (h : certificate z r = true)
    (B : Base N q b cutoff P) (G : GRH) (hq : 3 ≤ log q)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ segment r)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J (segment r)
      (view z.n 1.0005 (initial z false true r)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => markPrice (1/z.K) ↑(z.H-u:ℕ)
  have hp : Ready z false true (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,cap_le false,(seed_val z false).symm.le,
      prime_seed hc hr,fun _ => major_mark _ _,?_⟩
    intro K I A k he' ha hk u hu
    have hm := B.marked_price G hq he' ha htime hr le_rfl
      (show log I.prod ≤ k*(1/(z.K:ℝ)) by linarith only [hu,Nat.cast_nonneg (α:=ℝ) u]) hk
    apply hm.trans
    unfold marked_raw ps markPrice
    have hη : 0 ≤ eta := by unfold eta; norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (by linarith only [hu,credit z.H u]) hη) le_rfl) (by positivity))
      (exp_pos _).le
  exact hp.replay_ok he (head_ok (prime_ok h true)).1

theorem reflected_initial (hv : valid z = true) (h : certificate z r = true)
    (hs : Input c N P C M)
    (pr : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.01 (initial z true false 29)) :=
by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => productPrice (1/z.K) z.H ↑(z.H-u:ℕ)
    (val z.W) (z.G/z.d) (val z.m)
  have hp : Ready z true false (fast z.K z.n) (slow z.K z.n) (reflectedSample c N P key C)
      (M/0.2814) t 1.01 (17*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [pr.time,pr.within,pr.height],hc.odd,
      hc.cap_bound,by norm_num,cap_le true,(seed_val z true).symm.le,
      hs.product_seed pr.height,?_,?_⟩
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
      exact hs.bound pr he' ha hk (u:=↑(z.H-u:ℕ)) (by linarith only [hu,credit z.H u])
  exact hp.replay_ok he (head_ok (ref_ok h)).1

theorem small_initial (hv : valid z = true) (h : certificate z r = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = segment r)
    (hmin : 6 ≤ log N * v (P ++ seven)) (mark : Bool) (hm : mark = true → 3 ≤ log q) :
    Covers (data N q cutoff key P) 1 t (1/z.K) [] (P ++ seven)
      (view z.n 1.0005 (initial z false mark r)) := by
  rw [he]
  cases mark
  · exact prime_initial hv h B G htime hr (by simpa using he) hmin
  · exact marked_initial hv h B G (hm rfl) htime hr (by simpa using he) hmin

end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.small_initial
#print axioms SpectralChen.Resolvent.Finite.Lower.all_checked
#print axioms SpectralChen.Resolvent.Finite.Lower.prime_initial
#print axioms SpectralChen.Resolvent.Finite.Lower.reflected_initial
