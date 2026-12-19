import SpectralChen.Transfer.GlobalResolventMicroRates
import SpectralChen.Transfer.GlobalResolventMicroSegment

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes SignedReflection.Targets
open SpectralChen.Intervals.Rows (B)
open SpectralChen.Intervals.Rows.Quadratic (starred)
variable {N q b k hi iz : ℕ} {I J : List ℕ} {z t : ℝ} {mark : Bool} {T : Table}

theorem Table.gate_le (h : T.check = true) (he : T.primes = J ++ I)
    (hl : I.length ≤ 8) (hp : 0 < I.prod) : log I.prod ≤ (gate I:ℝ)/64 := by
  have hh := (Table.checked h).2.2.1
  rw [he] at hh
  have hI : T.valid I = true := by
    clear * - hh
    induction J with
    | nil => exact hh
    | cons p J ih =>
      simp only [List.cons_append,Table.valid,Bool.and_eq_true] at hh
      exact ih hh.1.1.1
  have hg : T.checkOffer I = true := by
    cases I with
    | nil => exact hI
    | cons p I =>
      simp only [Table.valid,Bool.and_eq_true] at hI
      exact hI.2
  rw [Table.checkOffer,ite_eq_left hl,Bool.and_eq_true] at hg
  simpa using log_bound (a:=gate I) hp (by decide : 0 < 64) (of_decide_eq_true hg.2)

theorem height (hm : 25 ∣ hi) :
    ((ordinary hi iz mark).H:ℝ)/32 = (hi:ℝ)/400 := by
  have h₁ : ((ordinary hi iz mark).H:ℝ) * 25 = (hi:ℝ)*2 := by
    exact_mod_cast Nat.div_mul_cancel (dvd_mul_of_dvd_left hm 2)
  linarith

theorem seed_ordinary :
    val (ordinary hi iz mark).seed = 2*(((ordinary hi iz mark).H:ℝ)/32) := by
  norm_num [Table.seed,ordinary,val,S]
  <;> ring

theorem ordinary_ready (h : (ordinary hi iz mark).check = true)
    (hm : 25 ∣ hi) (ht : t ≤ log N/2) (hr : log N ≤ (hi:ℝ)/400)
    (U : Base N q b z (ordinary hi iz mark).primes)
    (G : Uniform N q b z (shiftC mark))
    (hv : 3 ≤ 21*v (ordinary hi iz mark).primes) :
    Ready (ordinary hi iz mark) (data N z q (ordinary hi iz mark).primes) 1 1.001 t := by
  let T := ordinary hi iz mark
  have ho : ∀ p ∈ T.primes, 3 ≤ p := fun p hp => ((U.cover p).mp hp).2.1
  have hV := (prob_range (N:=N) U.nodup ho).2.2
  have hmin := hv.trans (mul_le_mul_of_nonneg_right U.low hV.le)
  have hz : log N ≤ (T.H:ℝ)/32 := by rw [height hm]; exact hr
  have hlat := finite_prime_cap U.hn U.positive (by linarith only [U.low]) U.nodup U.cover U.clear hmin
  refine ⟨h,by norm_num,ht.trans (by linarith only [hz]),ho,hlat.cap_bound,by norm_num,
    ?_,?_,?_⟩
  · norm_num [Table.capInt,ordinary,val,ceilQuot,S]
  · rw [seed_ordinary]
    exact prime_seed hlat hz
  · intro J I A k he ha hfit hl hk
    have hs : I ⊆ T.primes := by rw [he]; exact List.subset_append_right _ _
    have hg := Table.gate_le h he hl (list_primes_pos (U.arith hs).1)
    have hki : (gate I:ℝ)/64 ≤ k*(1/(64:ℝ)) := by
      rw [←div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
    exact (U.price G he ha ht hz hg hki hfit).trans (fee_price T I k)

theorem marked_reading (g : GRH) (hn : 4 ≤ N) (he : Even N)
    (hl : 21 ≤ log N) (hu : log N ≤ 43)
    (hz : 40 ≤ iz) (hz' : iz ≤ 69) (hm : 25 ∣ hi) (hr : log N ≤ (hi:ℝ)/400)
    (hp : b.Prime) (hb : exp (iz/16) < (b:ℝ)) (hq : q=b ∨ q=b^2)
    (hN : N.Coprime q) (h : (ordinary hi iz true).check = true)
    (hk : k*(1/(64:ℝ)) ≤ log N/2 - log q) :
    let T := ordinary hi iz true
    starred N (exp (iz/16)) q ≤ B .first N (exp (iz/16)) *
      (1+(view T.n 1.001 T.initial k).1)/q.totient := by
  obtain ⟨h₀,h₁,hd,hv,hV⟩ := segment_ok hz hz'
  have h₃ : 13 ≤ b := by
    have : 12 < b := by exact_mod_cast h₀.trans_lt hb
    omega
  have hb' := marked_base (by omega : 0 < N) hl h₁ hd hv hp hb hq hN
  have hm' := marked g hl hu h₁ hp h₃ hq hN
  have hc := (ordinary_ready h hm le_rfl hr hb' hm' hV).covers
  exact (prime_reading hn he hb'.positive hd hv hc hk).2

theorem plain_reading (g : GRH) (hn : 4 ≤ N) (he : Even N)
    (hl : 21 ≤ log N) (hu : log N ≤ 43)
    (hz : 40 ≤ iz) (hz' : iz ≤ 69) (hm : 25 ∣ hi) (hr : log N ≤ (hi:ℝ)/400)
    (h : (ordinary hi iz false).check = true)
    (hk : k*(1/(64:ℝ)) ≤ log N/2) :
    let T := ordinary hi iz false
    B .first N (exp (iz/16)) * (1-(view T.n 1.001 T.initial k).2) ≤
      starred N (exp (iz/16)) 1 := by
  obtain ⟨h₀,h₁,hd,hv,hV⟩ := segment_ok hz hz'
  have hb' := plain_base (by omega : 0 < N) hl h₁ hd hv
  have hm' := plain g hl hu h₁ (by omega)
  have hc := (ordinary_ready h hm le_rfl hr hb' hm' hV).covers
  simpa using (prime_reading (k:=k) hn he hb'.positive hd hv hc (by simpa using hk)).1

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.marked_reading
#print axioms SpectralChen.Resolvent.Finite.Micro.plain_reading
