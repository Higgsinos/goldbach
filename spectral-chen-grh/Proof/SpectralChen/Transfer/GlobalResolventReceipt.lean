import SpectralChen.Transfer.GlobalResolventQuote
import SpectralChen.Clocks.GlobalLaneView

/-! Replay of the fixed-point part of the signed recurrence.
A receipt stores integer inequalities only, including the logarithmic
cutoffs. The initial 29 primes may be handled by seven quoted steps
and twenty-two ordinary steps. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

def opening : List ℕ :=
  [113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23] ++ seven

structure RateOk (K p j a : ℕ) : Prop where
  odd : 3 ≤ p
  upper : a ≤ S
  mass : S ≤ (p-2)*a
  shift : p*prec ≤ lower j K

structure QuoteOk (K : ℕ) (pay : Rule) (I : List ℕ) (l A B : ℕ) : Prop where
  sizeA : A < 2^98
  sizeB : B < 2^98
  charge : pay I A B
  shift : I.prod*prec ≤ lower l K

def refresh (n l A B fast slow : ℕ) (X : Pair) :=
  Lanes.head n l (quote n A B fast slow) X

def move (n c a j : ℕ) (X : Pair) := Lanes.step n c a j X X

inductive Receipt (K n c seed fast slow : ℕ) (pay : Rule) : List ℕ → Pair → Prop where
  | nil {A B : ℕ} (h : QuoteOk K pay [] 0 A B) :
      Receipt K n c seed fast slow pay []
        (refresh n 0 A B fast slow (Lanes.start n c seed))
  | cons {I : List ℕ} {X : Pair} {p j a l A B : ℕ}
      (hprev : Receipt K n c seed fast slow pay I X)
      (hx : X.check n = true)
      (hr : RateOk K p j a) (h : QuoteOk K pay (p::I) l A B) :
      Receipt K n c seed fast slow pay (p::I)
        (refresh n l A B fast slow (move n c a j X))
  | plain {I : List ℕ} {X : Pair} {p j a : ℕ}
      (hprev : Receipt K n c seed fast slow pay I X)
      (hx : X.check n = true)
      (hr : RateOk K p j a) :
      Receipt K n c seed fast slow pay (p::I) (move n c a j X)

variable {K n c seed fast slow p j a l A B : ℕ} {cap w H s : ℝ} {pay : Rule}
    {price : Price} {I : List ℕ} {X : Pair} {U : SignedStep.Bounds}

theorem Receipt.odd (h : Receipt K n c seed fast slow pay I X) :
    ∀ p ∈ I, 3 ≤ p := by
  induction h with
  | nil => simp
  | cons _ _ hr _ ih | plain _ _ hr ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hr.odd
    · exact ih q hq

theorem RateOk.bounds (h : RateOk K p j a) (hk : 0 < K) :
    Finite.mass p ≤ val a ∧ log p ≤ j*(1/(K:ℝ)) := by
  have hp := h.odd
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · rw [Finite.mass,val,div_le_div_iff₀ (by linarith) positive,one_mul,mul_comm]
    have he : (S:ℝ) ≤ (↑(p-2:ℕ):ℝ)*a := by exact_mod_cast h.mass
    rwa [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat] at he
  · rw [← div_eq_mul_one_div]
    exact log_bound (by omega) hk h.shift

theorem guards_start (hc : c < lim) (hb : seed < lim)
    (hcap : cap ≤ val c) (hseed : s ≤ val seed)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) :
    Guards w H (fun _ => (s,cap)) (view n cap (Lanes.start n c seed)) := by
  intro k hk
  have hi := hmax k hk
  obtain ⟨hu,hd⟩ := lane_start hi hc hb
  rw [view_at _ _ hi,hu,hd]
  exact ⟨hseed,le_min le_rfl hcap⟩

theorem guards_refresh (hm : Major K price pay) (ht : Tables K n fast slow)
    (h : QuoteOk K pay I l A B) (ho : ∀ p ∈ I, 3 ≤ p)
    (hmax : ∀ k : ℕ, k*(1/(K:ℝ)) ≤ H/2 → k < n)
    (hx : X.wide n) (hu : Guards (1/K) H U (view n cap X)) :
    Guards (1/K) H (cut (1/K) price I U)
      (view n cap (refresh n l A B fast slow X)) := by
  have hp : 0 < I.prod := by
    clear * - ho
    induction I with
    | nil => simp
    | cons p I ih =>
      have hh := ho p List.mem_cons_self
      rw [List.prod_cons]
      exact Nat.mul_pos (by omega) (ih fun p hp => ho p (List.mem_cons_of_mem _ hp))
  have hl := log_bound hp ht.pos h.shift
  intro k hk
  have hi := hmax k hk
  have hv := hu k hk
  rw [view_at _ _ hi] at hv
  obtain ⟨hx₁,hx₂⟩ := lane_head hi hx (quote_small n A B fast slow) l
  rw [refresh,view_at _ _ hi,hx₁,hx₂]
  by_cases hle : l ≤ k
  · have hk' : log I.prod ≤ k*(1/(K:ℝ)) := by
      rw [← div_eq_mul_one_div]
      exact hl.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))
    have hy := hm.quote_bound ht ho h.charge h.sizeA h.sizeB hi
    rw [ite_eq_left hle,ite_eq_left hle,val_min,val_min,cut,ite_eq_left hk']
    exact ⟨min_le_min hv.1 hy,le_min ((min_le_left _ _).trans (hv.2.trans (min_le_left _ _)))
      (min_le_min (hv.2.trans (min_le_right _ _)) hy)⟩
  · rw [ite_eq_right hle,ite_eq_right hle]
    exact (cut_le _ _ _ _ k).trans hv

theorem Receipt.head (h : Receipt K n c seed fast slow pay I X)
    (hm : Major K price pay) (ht : Tables K n fast slow)
    (hc : c < lim) (hb : seed < lim)
    (hc₀ : 0 ≤ cap) (hcap : cap ≤ val c) (hseed : s ≤ val seed)
    (hmax : ∀ k : ℕ, k*(1/(K:ℝ)) ≤ H/2 → k < n) :
    Head cap (1/K) H s price I (view n cap X) := by
  induction h with
  | nil h =>
    have hstart : (Lanes.start n c seed).bounded n := ⟨fits_fill _ hb,fits_fill _ hc⟩
    exact .nil (view_valid _ hc₀ _) (guards_refresh hm ht h (by simp) hmax hstart.wide
      (guards_start hc hb hcap hseed hmax))
  | @cons I X p j a l A B hprev hx hr h ih =>
    obtain ⟨ha,hj⟩ := hr.bounds ht.pos
    have hx' := Pair.check_spec hx
    exact .cons ih ha hj (view_valid _ hc₀ _) (guards_refresh hm ht h
      (Receipt.odd (.cons hprev hx hr h)) hmax (step_wide hx' hx'.wide hc hr.upper j)
      (view_step hx' hc hr.upper hcap hmax j))
  | @plain I X p j a hprev hx hr ih =>
    obtain ⟨ha,hj⟩ := hr.bounds ht.pos
    exact .plain ih ha hj (view_valid _ hc₀ _) (view_step (Pair.check_spec hx)
      hc hr.upper hcap hmax j)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Receipt.head
