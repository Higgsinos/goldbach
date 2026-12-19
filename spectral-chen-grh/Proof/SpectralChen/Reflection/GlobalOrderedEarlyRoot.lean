import SpectralChen.Reflection.GlobalOrderedEarlyBand
import SpectralChen.Prime.GlobalMicroStar
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 1800000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

def P : List ℕ := [7,5,3]
def Z := exp (38/16)

theorem Z_bounds : 10 ≤ Z ∧ Z < 11 := by
  unfold Z
  have hl := log_bound (a:=38) (b:=16) (x:=10) (by decide) (by decide) (by decide +kernel)
  have hu := Mark.log_lower (by norm_num : (0:ℝ)<11) 111
  norm_num at hl hu
  exact ⟨(log_le_iff_le_exp (by norm_num)).mp (by linarith only [hl]),
    (lt_log_iff_exp_lt (by norm_num)).mp (by linarith only [hu])⟩

theorem cover (p : ℕ) : p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ Z := by
  have hp : p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 10 := by
    by_cases h : p ≤ 10
    · exact (show ∀ x : Fin 11, x.val ∈ P ↔ x.val.Prime ∧ 3 ≤ x.val ∧ x.val ≤ 10 by decide) ⟨p,by omega⟩
    simp [P,h]; omega
  rw [hp]
  have hz := Z_bounds
  constructor
  · exact fun h => ⟨h.1,h.2.1,(show (p:ℝ) ≤ 10 by exact_mod_cast h.2.2).trans hz.1⟩
  intro h
  have : p < 11 := by exact_mod_cast h.2.2.trans_lt hz.2
  exact ⟨h.1,h.2.1,by omega⟩

theorem vP : v P = 5/16 := by norm_num [P,v,g]
theorem nodup : P.Nodup := by decide
theorem odd (p : ℕ) (hp : p ∈ P) : 3 ≤ p := ((cover p).mp hp).2.1

theorem probP (N : ℕ) : prob N P = V N Z := by
  simpa [Micro.primeReference,prob] using Micro.reference_value (N:=N) (q:=1) nodup cover

theorem density (N : ℕ) : 5/16 ≤ V N Z := by
  rw [← vP,← probP]
  exact (prob_range nodup odd).1

def measure (N q b : ℕ) (I : List ℕ) :=
  ap N 1 (masked N I (weights N q b Z))

theorem equal (he : Even N) (hN : N.Coprime q) (hb : b ∣ q) :
    starred N Z q = measure N q b P := by
  unfold starred measure ap
  refine sum_congr rfl fun n hn => ?_
  have ht := mem_range.mp hn
  simp only [one_dvd,ite_true,masked,weights,mask_value P ht]
  by_cases hd : q ∣ N-n
  · rw [ite_eq_left hd,star_delete ht hN hb hd]
    by_cases hw : starWeight N (starPrimes N Z b) n = 0
    · simp [hw]
    simp [mask_rough he ht cover hw,hd]
  simp [hd]

theorem mono (hs : I ⊆ P) : measure N q b P ≤ measure N q b I := by
  unfold measure ap
  refine sum_le_sum fun n hn => ?_
  have ht := mem_range.mp hn
  simp only [one_dvd,ite_true,masked,mask_value P ht,mask_value I ht]
  apply mul_le_mul_of_nonneg_left
  · split
    · rename_i h
      rw [ite_eq_left (show ∀ p ∈ I, p ∣ N ∨ ¬ p ∣ N-n from fun p hp => h p (hs hp))]
    exact ite_nonneg zero_le_one le_rfl
  exact ite_nonneg (star_nonneg _ ht) le_rfl

def rate (q : ℕ) (I : List ℕ) (c R : ℝ) :=
  2^I.length * (6/R * (eta*(log q+log I.prod/2)+c))

theorem rate_pos (h : Uniform N q b Z c) : 0 ≤ rate q I c (√N) := by
  have he := mul_nonneg (show 0 ≤ eta by norm_num [eta]) (log_natCast_nonneg I.prod)
  have ht : 0 ≤ eta*(log q+log I.prod/2)+c := by linarith only [he,h.1]
  unfold rate
  positivity

theorem reading (hn : 0 < N) (hq : 0 < q) (hs : I ⊆ P)
    (hcop : ∀ p ∈ P, q.Coprime p)
    (hid : I.Nodup) (h : ((q*I.prod:ℕ):ℝ) ≤ √N)
    (G : Uniform N q b Z c) :
    |measure N q b I - prob N I * ((N:ℝ)/6/q.totient)| ≤
      ((N:ℝ)/6) * v I * rate q I c (√N) := by
  have hip : ∀ p ∈ I, Nat.Prime p := fun p hp => ((cover p).mp (hs hp)).1
  have hi := list_primes_pos hip
  have he : ∀ p, Nat.Prime p → p ∣ I.prod → p ∈ starPrimes N Z b := by
    intro p hp hd
    exact (mem_starPrimes hn).mpr ⟨hp,Or.inl
      ((cover p).mp (hs (prime_of_list_dvd hp hip hd))).2.2⟩
  have hw : Support N (I.prod*1) (weights N q b Z) := by
    rw [mul_one]
    intro n h' hw
    exact star_support he n h' (fun e => hw (by simp [weights,e]))
  let a := √N * (eta*log q+c)
  let f := √N * eta
  have ha : 0 ≤ a := mul_nonneg (sqrt_nonneg _) G.1
  have hf : 0 ≤ f := mul_nonneg (sqrt_nonneg _) (by norm_num [eta])
  have hl (m : ℕ) (hm : m ∣ I.prod) :
      Band N (m*1) (weights N q b Z) ((N:ℝ)/6/q.totient) (a+f*log m) := by
    rw [mul_one]
    have hmp := Nat.pos_of_dvd_of_pos hm hi
    have : NeZero m := ⟨hmp.ne'⟩
    have hc := (list_coprime hcop).of_dvd_right (hm.trans (show I.prod ∣ P.prod by
      obtain ⟨L,hperm,hsub⟩ := List.subperm_iff.mp (List.subperm_of_subset hid hs)
      rw [← hperm.prod_eq]
      exact hsub.prod_dvd_prod))
    apply (G.2 m hc ((Nat.cast_le.mpr (Nat.mul_le_mul_left q
      (Nat.le_of_dvd hi hm))).trans h) (fun p hp hd => he p hp (hd.trans hm))).widen
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    exact le_of_eq (by unfold a f; ring)
  have ht := (Band.ladder hid (fun p hp => ⟨hip p hp,odd _ (hs hp),Nat.coprime_one_right _⟩)
    ha hf hl hw).ap_bound (Nat.coprime_one_right _)
  simp only [Nat.totient_one,Nat.cast_one,div_one] at ht
  apply ht.trans
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  unfold a f rate
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

end SpectralChen.Resolvent.Finite.Early
