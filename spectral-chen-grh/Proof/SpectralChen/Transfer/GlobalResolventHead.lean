import SpectralChen.Transfer.GlobalResolventFiniteRows

/-! Directed rounding at the initial coordinates. A verified table may
use a different staircase at each step, and need only pay for entries
whose budgets are at most H/2. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep

abbrev Price := List ℕ → ℕ → ℝ

def cut (w : ℝ) (price : Price) (I : List ℕ) (X : Bounds) : Bounds := fun k =>
  if log I.prod ≤ k*w then
    (min (X k).1 (price I k),min (X k).2 (price I k))
  else X k

def Guards (w H : ℝ) (X Y : Bounds) := ∀ k : ℕ, k*w ≤ H/2 → X k ≤ Y k

/-- The list in Head is written from the largest prime to the smallest.
The first seven updates can all use the minimum with the spectral price.
Subsequent coordinates may use plain steps. -/
inductive Head (cap w H seed : ℝ) (price : Price) : List ℕ → Bounds → Prop where
  | nil {U : Bounds}
      (hu : Valid cap U)
      (hpay : Guards w H (cut w price [] (fun _ => (seed,cap))) U) : Head cap w H seed price [] U
  | cons {p j : ℕ} {I : List ℕ} {x : ℝ} {U V : Bounds}
      (hprev : Head cap w H seed price I U)
      (hx : mass p ≤ x) (hj : log p ≤ j*w) (hv : Valid cap V)
      (hpay : Guards w H (cut w price (p::I) (step cap x j U)) V) :
      Head cap w H seed price (p::I) V
  | plain {p j : ℕ} {I : List ℕ} {x : ℝ} {U V : Bounds}
      (hprev : Head cap w H seed price I U)
      (hx : mass p ≤ x) (hj : log p ≤ j*w) (hv : Valid cap V)
      (hpay : Guards w H (step cap x j U) V) : Head cap w H seed price (p::I) V

variable {D : Sample} {s cap t w H seed : ℝ} {price : Price} {I J L : List ℕ}
  {X Y U : Bounds} {k : ℕ}

theorem cut_le (w : ℝ) (price : Price) (I : List ℕ) (X : Bounds) : cut w price I X ≤ X := by
  intro k
  unfold cut
  split
  · exact ⟨min_le_left _ _,min_le_left _ _⟩
  · exact le_rfl

theorem cut_outer {l y : ℝ} {Z : ℝ × ℝ}
    (hl : log I.prod ≤ l) (hk : l ≤ k*w) (hp : price I k ≤ y)
    (hx : X k ≤ Z) : cut w price I X k ≤ (min Z.1 y,min Z.2 y) := by
  rw [cut,ite_eq_left (hl.trans hk)]
  exact ⟨min_le_min hx.1 hp,min_le_min hx.2 hp⟩

theorem guards_cut {l : ℝ} {r : ℕ → ℝ} {Z : Bounds}
    (hl : log I.prod ≤ l) (hz : Guards w H X Z)
    (hp : ∀ k : ℕ, k*w ≤ H/2 → l ≤ k*w → price I k ≤ r k)
    (hy : ∀ k : ℕ, k*w ≤ H/2 →
      (if l ≤ k*w then (min (Z k).1 (r k),min (Z k).2 (r k)) else Z k) ≤ Y k) :
    Guards w H (cut w price I X) Y := by
  intro k hk
  apply le_trans _ (hy k hk)
  split
  · rename_i h
    exact cut_outer hl h (hp k hk h) (hz k hk)
  · exact (cut_le _ _ _ _ k).trans (hz k hk)

theorem Covers.guards (hc : Covers D s t w J I X) (ht : t ≤ H/2) (hg : Guards w H X Y) :
    Covers D s t w J I Y := by
  intro A ha hact k hk
  have hn : 0 ≤ D.logProduct A := by
    unfold Sample.logProduct
    apply add_nonneg (log_natCast_nonneg _)
    clear * - A
    induction A with
    | nil => simp
    | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
  have h := hg k (hk.trans ((sub_le_self _ hn).trans ht))
  obtain ⟨hu,hd⟩ := hc _ ha hact k hk
  exact ⟨hu.trans h.1,hd.trans h.2⟩

theorem Head.valid (hh : Head cap w H seed price I U) : Valid cap U := by
  cases hh with
  | nil hu _ => exact hu
  | cons _ _ _ hu _ => exact hu
  | plain _ _ _ hu _ => exact hu

theorem Head.covers (hh : Head cap w H seed price I U)
    (hs : 0 < s) (ht : t ≤ H/2) (he : L = J ++ I) (ho : ∀ p ∈ L, 3 ≤ p)
    (hc : Cap D s cap L)
    (hb : Covers D s t w L [] (fun _ => (seed,cap)))
    (hp : ∀ {J I X}, L = J ++ I → Covers D s t w J I X →
      Covers D s t w J I (cut w price I X)) :
    Covers D s t w J I U := by
  induction hh generalizing J with
  | nil _ hpay =>
    rw [List.append_nil] at he
    subst J
    exact (hp (by simp) hb).guards ht hpay
  | @cons p j I x U V hprev hx hj hv hpay ih =>
    have hJ : L = (J++[p])++I := by simp [he]
    have h₁ := (ih hJ).advance hs he ho hc hprev.valid hj
    have h₂ := h₁.mono (mass_mono hprev.valid hx)
    exact (hp he h₂).guards ht hpay
  | @plain p j I x U V hprev hx hj hv hpay ih =>
    have hJ : L = (J++[p])++I := by simp [he]
    have h₁ := (ih hJ).advance hs he ho hc hprev.valid hj
    exact (h₁.mono (mass_mono hprev.valid hx)).guards ht hpay

def productPrice (w H S G m : ℝ) : Price := fun I k =>
  2^I.length / v I * debit H S G m (k*w)

open SpectralChen.Intervals.Rows.Ordered

theorem reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : ReflectInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (reflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.update r he hc)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Head.covers
#print axioms SpectralChen.Resolvent.Finite.reflected_head
