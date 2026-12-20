import Second.Early.LowSignedMass
import Chen.Estimates.Early.ReciprocalMicroMain

/-! The actual short ordered integral is priced with the complete
signed unit-group contraction in each true long prime bin, before
applying the finite reciprocal and spectral tail estimates. -/
noncomputable section
namespace Second.Early
open Finset Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
variable {c : Cell} {p q r s z y d l D u N w C T H : ℕ}

private def ExactPhase (p : ℕ) : Prop :=
  ∀ x y z : Fin p, y.val ≠ 0 →
    ((x.val*(y.val^11 % p))%p ≠ z.val ↔ x.val ≠ (y.val*z.val)%p)

private theorem exactPhase_aux (h : p=3 ∨ p=5 ∨ p=7) : ExactPhase p := by
  rcases h with rfl|rfl|rfl <;> unfold ExactPhase <;> decide +kernel

private theorem phase_read (h : p=3 ∨ p=5 ∨ p=7) (hq : q.Prime) (hq' : 7<q)
    (hr : r.Prime) (hr' : 7<r) :
    (turn N (q*r)%p ≠ cls s%p ↔ N%p ≠ (q*r*s)%p) := by
  have hp : p.Prime := by rcases h with rfl|rfl|rfl <;> decide
  have hd : p∣105 := by rcases h with rfl|rfl|rfl <;> decide
  have hb : (q*r)%p ≠ 0 := by
    intro hh
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hh) with h'|h'
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h'; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h'; omega
  have hux := exactPhase_aux h ⟨N%p,Nat.mod_lt _ hp.pos⟩ ⟨(q*r)%p,Nat.mod_lt _ hp.pos⟩
    ⟨s%p,Nat.mod_lt _ hp.pos⟩ hb
  rw [turn,cls,cls,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,
    Nat.mul_mod N,Nat.pow_mod (q*r),Nat.mul_mod (q*r) s]
  exact hux

private theorem turn_pass_exact (hq : q.Prime) (hq' : 7<q) (hr : r.Prime) (hr' : 7<r) :
    pass (turn N (q*r)) (cls s) = pass N (q*r*s) := by
  apply Bool.eq_iff_iff.mpr
  unfold SignedReflection.Reciprocal.Micro.pass
  simp only [decide_eq_true_eq]
  rw [phase_read (p:=3) (by decide) hq hq' hr hr',
    phase_read (p:=5) (by decide) hq hq' hr hr',
    phase_read (p:=7) (by decide) hq hq' hr hr']

/-- A full-vector coordinate bound. The spectral response is retained
throughout the coordinate inequality and the weighted bin sum. -/
theorem atom_spectral_bound (hw : Window c N D u w) (hn : 0<N)
    (hq : q.Prime) (hq7 : 7<q) (hr : r.Prime) (hr7 : 7<r)
    (hs : s.Prime) (hs7 : 7<s) (hk : D<bin q+bin r+bin s+1024) :
    atom c N q r s ≤ 1/(s:ℝ)*unitResponse105 (turn N (q*r)) (cls s)*
      lane32 w (D-(bin q+bin r+bin s)) := by
  have htest : test N (q*r*s)=unitResponse105 (turn N (q*r)) (cls s) := by
    rw [unitResponse105_read (unit105_of_prime_class hs hs7)]
    unfold test
    rw [turn_pass_exact hq hq7 hr hr7]
  unfold atom
  rw [htest]
  have gx := c.G_bounds (log r)
  have gy := c.G_bounds (log s)
  have gg : c.G (log r)*c.G (log s) ≤ 1 := mul_le_one₀ gx.2 gy.1 gy.2
  have hxp : 0≤arg N q r s*c.W (arg N q r s) :=
    mul_nonneg (by unfold arg; positivity) (c.W_bounds _).1
  have hbase := (mul_le_of_le_one_left hxp gg).trans (win_point hw hn hq hr hs hk)
  have hres := (unitResponse105_bounds (turn N (q*r)) (cls s)).1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase hres)
    (by positivity : 0≤(E:ℝ)/s)).trans_eq ?_
  have hsp : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne_zero
  field_simp [E_pos.ne',hsp]

lemma low_inner (hc : GridBox c z y d 1) (hw : Window c N D u w) (hn : 0 < N)
    (h : Curve y w n H) (hk : D-z-2*y < n) (hu : D-z-2*y < 512)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    (∑ s ∈ clipped c, atom c N q r s) ≤
      (score N:ℝ)/15 * atN R H (D-bin q-bin r-y) := by
  obtain ⟨hq,hq',-⟩ := hc.short_spec hq
  obtain ⟨hr,hr',-⟩ := hc.long_spec hr
  have hq7 := prime_seven hq (hc.zlow.trans hq')
  have hr7 := prime_seven hr (by have := hc.ylow; omega)
  have he := (turn_spec N q r hq hq7 hr hr7).1
  let k := D-bin q-bin r-y
  have hb : k ≤ D-z-2*y := by unfold k; omega
  rw [←he]
  apply le_trans _ (h.denom (t:=turn N (q*r))
    (Nat.mod_lt _ (by decide : 0 < 105)) (hb.trans_lt hk) (hb.trans_lt hu) (window_zero hw))
  let S := clipped c
  have hS : ∀ s ∈ S, s.Prime ∧ y ≤ bin s ∧ bin s < 834 := by
    intro s hs
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    obtain ⟨hs,hy,-⟩ := hc.long_spec hs
    exact ⟨hs,hy,hb⟩
  change (∑ s∈S,atom c N q r s) ≤ _
  rw [←sum_fiberwise_of_maps_to (t:=range (834-y)) (g:=fun s => bin s-y)
    (fun s hs => mem_range.mpr (by have := hS s hs; omega))]
  refine sum_le_sum fun j hj => ?_
  let U := group S y j
  have hU : ∀ s ∈ U, s.Prime ∧ bin s = y+j := by
    intro s hs
    obtain ⟨hs,hj⟩ := mem_filter.mp hs
    obtain ⟨hs,hy,-⟩ := hS s hs
    exact ⟨hs,by omega⟩
  have hj' := mem_range.mp hj
  have hh : (∑ s ∈ U, 1/(s:ℝ)*unitResponse105 (turn N (q*r)) (cls s)) ≤
      (masked (turn N (q*r)) (y+j):ℝ)/E := by
    refine lowSpectral_mass_bound (by have := hc.ylow; omega) (by omega) U ?_
    intro s hs
    obtain ⟨hs,he⟩ := hU s hs
    rw [←he]
    exact ⟨hs,bin_exp hs⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (lane32 w (k-j))))
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,he⟩ := hU s hs
  have hs7 := prime_seven hs (by have := hc.ylow; omega)
  rw [show k-j=D-(bin q+bin r+bin s) by unfold k; omega]
  exact atom_spectral_bound hw hn hq hq7 hr hr7 hs hs7 (by omega)

lemma low_double_inner (G : GRH) (hc : GridBox c z y d 1)
    (hw : Window c N D u w) (hn : 0 < N) (hd : D ≤ d) (hc' : d ≤ z + 1668)
    (h : Curve y w n H) (hk : d-z-2*y < n) (hu : d-z-2*y < 512)
    (hq : q ∈ c.short N) :
    (∑ r ∈ c.long, ∑ s ∈ c.long, (E:ℝ)/r * atom c N q r s) ≤
      (score N:ℝ)/15 * quote (fun j => longPrice 2 (y+j)) (atN R H)
        (d-z-2*y) 2 (834-y) (D-bin q-2*y) := by
  have hh := hc.short_spec hq
  have hsym : ∀ r s, (E:ℝ)/r * atom c N q r s = (E:ℝ)/s * atom c N q s r := by
    intro r s
    unfold atom arg
    rw [mul_right_comm q r s]
    ring
  have hzero : ∀ r ∈ c.long, ∀ s ∈ c.long, 834 ≤ bin r → 834 ≤ bin s →
      (E:ℝ)/r * atom c N q r s = 0 := by
    intro r hr s hs hr' hs'
    have he := outside hw hn hh.1 (hc.long_spec hr).1 (hc.long_spec hs).1 (by omega)
    simp [atom,he]
  rw [split_double c.long (fun r s => (E:ℝ)/r * atom c N q r s) hsym hzero]
  have ha : Above c.long y := fun p hp => ⟨(hc.long_spec hp).1,(hc.long_spec hp).2.1⟩
  have hb : ∀ p ∈ c.long, bin p-y < d-z-2*y := by
    intro p hp
    have := hc.long_spec hp
    omega
  have he := weighted G ha (by have := hc.ylow; omega) hb 2 (atN R H) h.zero
    (by omega : D-bin q-2*y ≤ d-z-2*y)
  have he' : (∑ r ∈ c.long, (E:ℝ)/r * feeAt 2 (bin r) *
      atN R H (D-bin q-2*y-(bin r-y))) ≤
      ↑(quote (fun j => longPrice 2 (y+j)) (atN R H)
        (d-z-2*y) 2 (834-y) (D-bin q-2*y)) := by
    simpa only [quote,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using he
  apply le_trans _ (mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ (score N:ℝ)/15))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [←mul_sum]
  have heq : D-bin q-2*y-(bin r-y) = D-bin q-bin r-y := by have := hc.long_spec hr;omega
  rw [heq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (low_inner hc hw hn h (by omega) (by omega) hq hr) (by positivity))
    (by positivity))
  exact le_of_eq (by ring)


lemma low_integral (G : GRH) (hc : GridBox c z y d 1)
    (hw : Window c N D u w) (hn : 0 < N) (hd : D ≤ d) (hc' : d ≤ z + 1668)
    (h : Curve y w n H) (hk : d-z-2*y < n) (hu : d-z-2*y < 512)
    (hp : mainSafe z y d n H) :
    c.L N (test N) ≤ c.b/4 * ((N:ℝ)/E^3 * ((score N:ℝ)/15 * mainPay z y d n H D)) := by
  have gh : Above (c.short N) z :=
    fun p hp => ⟨(hc.short_spec hp).1,(hc.short_spec hp).2.1⟩
  have gm : ∀ p ∈ c.short N, bin p-z < d-2*y-2-z := by
    intro p hp
    have := hc.short_spec hp
    omega
  have hz := hc.zlow
  have he := short_cost 2 (834-y) (r:=mainR y) (f:=atN R H) (n:=n)
    (k:=D-z-2*y) (b:=d-z-2*y) hp h.zero (by omega) (by omega) (by omega)
    (by have := hc.qhi; omega) gh gm
  rw [Cell.L_eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg c.bpos.le (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ score N/15))
    (by positivity : (0:ℝ) ≤ N/(E:ℝ)^3))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have gq := hc.short_spec hq
  have hdq := low_double_inner G hc hw hn hd hc' h hk hu hq
  rw [show D-z-2*y-(bin q-z) = D-bin q-2*y by omega]
  apply le_trans (b:= (N:ℝ)/E^3 * ((E:ℝ)/q *
      ∑ r ∈ c.long, ∑ s ∈ c.long, (E:ℝ)/r * atom c N q r s))
  · apply le_of_eq
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have h1 := gq.1.pos
    have h2 := (hc.long_spec hr).1.pos
    have h3 := (hc.long_spec hs).1.pos
    have h4 := E_pos
    unfold atom
    rw [show arg N q r s*c.W (arg N q r s) =
      ((q:ℝ)*r*s/N)*c.W ((↑(q*r*s:ℕ):ℝ)/N) by simp [arg]]
    field_simp
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdq (show (0:ℝ) ≤ E/q by positivity))
      (show (0:ℝ) ≤ N/(E:ℝ)^3 by positivity)).trans_eq ?_
    unfold mainR; ring

end Second.Early
