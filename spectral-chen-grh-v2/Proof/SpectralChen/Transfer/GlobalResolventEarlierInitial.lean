import SpectralChen.Transfer.GlobalResolventEarlierRows
import SpectralChen.Transfer.GlobalResolventEarlierCert

noncomputable section
namespace SpectralChen.Resolvent.Finite.Earlier
open Real Lanes
open OpeningGroup (capInt rate cap_le)
open Middle (Ready valid_spec covers_range Input)
variable {z : OpeningGroup} {ref : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair} {prices : ℕ → Price}

section
variable (h : Ready z ref x y D a t cap seed L prices)
include h

theorem replay_ok (he : L = J ++ I) (hc : check z ref x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : z.seed ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := valid_spec z h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (z.seed ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (covers_range z h.valid h.tables))) saves hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (covers_range z h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ saves hc.2).2
    · exact h₂

end
open SpectralChen.Intervals.Rows.Quadratic (eta)
private theorem credit (H u : ℕ) : (H:ℝ) - 2*u ≤ ↑(H-2*u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-2*u:ℕ) + 2*u := by exact_mod_cast (show H ≤ H-2*u + 2*u by omega)
  linarith

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : Middle.valid z = true) (h : certificate z = true)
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
  exact replay_ok hp he (head_ok h false).1

theorem reflected_initial (hv : Middle.valid z = true) (h : certificate z = true)
    (hs : Input c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) :=
by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => Middle.productPrice (1/z.K) z.H ↑(z.H-2*u:ℕ)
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
      exact Middle.major_product _ _ _ hm le_rfl hW' hd le_rfl hb
    · intro K I A k he' ha hk u hu
      exact PriceInput.bound hs r he' ha hk (u:=↑(z.H-2*u:ℕ)) (by linarith only [hu,credit z.H u])
  exact replay_ok hp he (head_ok h true).1

end SpectralChen.Resolvent.Finite.Earlier
#print axioms SpectralChen.Resolvent.Finite.Earlier.all_checked
#print axioms SpectralChen.Resolvent.Finite.Earlier.prime_initial
#print axioms SpectralChen.Resolvent.Finite.Earlier.reflected_initial
