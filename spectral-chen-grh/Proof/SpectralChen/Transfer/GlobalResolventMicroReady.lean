import SpectralChen.Transfer.GlobalResolventMicroPoly

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {p : Row} {m k N : ℕ} {I J : List ℕ} {c : Cell} {C t key : ℝ}

theorem time (h : 25 ∣ p.hi) :
    ((reflected p m).H:ℝ)/32 = (price p).H := height (iz:=p.iz) (mark:=false) h

theorem seed_reflected (p : Row) (m : ℕ) :
    val (reflected p m).seed = 20*(((reflected p m).H:ℝ)/32) := by
  norm_num [Table.seed,reflected,val,S]
  ring

theorem lookup (he : (reflected p m).primes = J ++ I) (hl : I.length ≤ 8) :
    (reflected p m).entry I = refFee p m I := by
  have hh := suffix (k:=count p.iz) he
  change (((List.range 9).map (fun i => refFee p m (Lower.segment i)))[I.length]?).getD default = _
  rw [List.getElem?_map,List.getElem?_eq_getElem
    (show I.length < (List.range 9).length by simp; omega),List.getElem_range]
  change refFee p m (Lower.segment I.length) = _
  rw [hh]

theorem price_bound (h : coeffCheck p = true) (hm : 0 < m)
    (he : (reflected p m).primes = J ++ I) (hl : I.length ≤ 8)
    (ho : ∀ q ∈ I, 3 ≤ q) (k : ℕ) :
    let T := reflected p m
    charge (price p) (m/S) (gap p/800) (32 * rem T.m k) (k*(1/64)) I ≤
      (T.entry I).amount T.m k := by
  have hh := suffix (k:=count p.iz) he
  have hi : ∀ q ∈ I, gentle q := hh ▸ all_gentle hl
  let x := rem (reflected p m).m k
  have hx : 0 ≤ x := by unfold x rem; positivity
  have hcost := fee_cover (I:=I) (p:=p) (m:=m) (A:=pref p I m)
    (f:=term (price p) (gap p/800) (32*x) (k*(1/64))) (y:=k*(1/64))
    hi hx (fun _ _ => origin h hm ho hx)
  dsimp only
  rw [lookup he hl]
  apply hcost.trans
  unfold Fee.eval eval3 Fee.amount x
  rw [show -(k*(1/(64:ℝ))) = -(k:ℝ)/64 by ring,
    show -(k:ℝ)/64/2 = -(k:ℝ)/128 by ring]
  exact le_of_eq (by ring)

theorem full_ready (h : (reflected p m).check = true) (ht : 25 ∣ p.hi)
    (hc : coeffCheck p = true) (hm : 0 < m)
    (hl : t ≤ log N/2) (hu : log N ≤ c.b)
    (hg : (gap p:ℝ)/800 ≤ t-c.b+2*c.Y)
    (hr : Input c N (reflected p m).primes C (m/S))
    (hp : Prices (price p) c N (reflected p m).primes C) :
    Ready (reflected p m) (reflectedSample c N (reflected p m).primes key C)
      ((m/S)/0.2814) 1.015 t := by
  let T := reflected p m
  have hT : t ≤ ((T.H:ℝ)/32)/2 := by rw [time ht]; linarith only [hl,hu,hp.height]
  have hs := scale_pos
  refine ⟨h,by positivity,hT,fun q hq => (hr.primes q hq).2,hr.finite_product_cap.cap_bound,
    by norm_num,?_,?_,?_⟩
  · norm_num [Table.capInt,reflected,val,ceilQuot,S]
  · rw [seed_reflected,time ht]
    exact hr.product_seed hp.height
  · intro J I A k he ha hfit hlen _
    have hh : t - k*(1/64) ≤ 32*rem T.m k := by
      have h₁ : (T.H:ℝ) ≤ ((T.H-k:ℕ):ℝ) + k := by exact_mod_cast (show T.H ≤ T.H-k+k by omega)
      rw [show T.m = T.H by rfl,rem]
      linarith only [hT,h₁]
    exact (hr.cost_bound hp he ha hfit hl hg hh).trans
      (price_bound hc hm he hlen (fun q hq => (hr.primes q (by rw [he]; simp [hq])).2) k)

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.full_ready
