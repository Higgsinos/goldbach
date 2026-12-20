import SpectralChen.Transfer.GlobalResolventFiniteCost
import SpectralChen.Transfer.GlobalResolventFiniteRoot
import SpectralChen.Transfer.GlobalResolventFiniteSurvival
import SpectralChen.Transfer.GlobalResolventTransport

/-! The reflected prefix update for a finite cell group. The same table
is valid on every cell satisfying the bounds H, G, S, m. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : Fourier.mass (c.short N) ≤ S
  long : ∀ d : ℕ, c.T5 d 0.5 0.60
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M

/-- Keep both incoming bounds below the prefix modulus, and take
their separate minima with the symmetric spectral price elsewhere. -/
def reprice (w H S G m : ℝ) (I : List ℕ) (U : Bounds) : Bounds := fun k =>
  if log I.prod ≤ k*w then
    let r := 2^I.length / v I * debit H S G m (k*w)
    (min (U k).1 r,min (U k).2 r)
  else U k

variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key : ℝ}

theorem PriceInput.of_grh (grh : smoothlimit_grh)
    (hL : 42 ≤ log N) (hH : c.b ≤ H) (hw : log N ≤ c.b) (ht : t ≤ log N/2)
    (hD : 2 ≤ exp ξ) (hY : ξ ≤ c.Y-c.h)
    (hr : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hs : Fourier.mass (c.short N) ≤ S)
    (hh : c.h = 1/64) (hu : 35.8 ≤ c.lo) (hy : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo)
    (hg : G ≤ t-c.b+2*c.Y) (hm : 0 < m) (hM : m ≤ M) :
    PriceInput c N P ξ t H S G m M :=
  ⟨hL,hH,hw,ht,hD,hY,hr,hs,c.finite_T5 grh hh hu hy hv,hg,hm,hM⟩

namespace ReflectInput

variable (h : ReflectInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r

theorem product_cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (reflection c N - reflectedRef c N P) (A ++ I) (kernel c N H S) := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hsub := List.Subset.trans hl hs.subset
  have hpr := fun p hm => hp p (hl hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hl)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ H/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht,r.time,r.height,r.within]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hd
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hpr p hm).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  rw [reflected_trace h.nodup hd hsub hpr ha',abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb

theorem update {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (reflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * kernel c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (kernel_payment (S:=S) h.positive hd hH r.time r.positive r.lower r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.product_cost r he)
    (kernel_cost _ _ _ hH) he hp
  intro A ha ha' k hk
  have hu := hc A ha ha' k hk
  unfold reprice
  split
  · rename_i hle
    have hx := hh A ha k hle hk
    exact ⟨le_min hu.1 hx.1,le_min hu.2 hx.2⟩
  · exact hu

end ReflectInput
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.PriceInput.of_grh
#print axioms SpectralChen.Resolvent.Finite.ReflectInput.update
