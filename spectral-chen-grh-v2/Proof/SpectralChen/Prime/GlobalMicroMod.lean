import SpectralChen.Transfer.GlobalResolventMicroPrime
import SpectralChen.Transfer.GlobalResolventSquare

/-! The two unramified prime residues modulo three induce one class of
quotients modulo six. In the ramified case the second class costs
exactly the extra local factor of the reference mass. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open SpectralChen.Resolvent (prob prob_cons prob_range v g_pos g)
open SpectralChen.Resolvent.Finite.Micro (reference_value primeReference)
set_option maxHeartbeats 1200000
variable {N d q t u : ℕ} {z b v₀ : ℝ} {P : List ℕ}

def classes (N : ℕ) := if 3 ∣ N then 2 else 1

theorem local_factor (N : ℕ) (hd : P.Nodup) (ho : ∀ p ∈ P, 3 ≤ p) (ht : 3 ∈ P) :
    classes N * v P ≤ prob N P := by
  induction P with
  | nil => simp at ht
  | cons p P ih =>
    have hP := (List.nodup_cons.mp hd).2
    have hp : ∀ p ∈ P, 3 ≤ p := fun x h => ho _ (List.mem_cons_of_mem _ h)
    have h := prob_range (N:=N) hP hp
    rw [prob_cons hd,v]
    rcases List.mem_cons.mp ht with h₀|h₀
    · subst p
      by_cases h₃ : 3 ∣ N
      · norm_num [classes,g,h₃]
        linarith only [h.1]
      · norm_num [classes,g,h₃]
        linarith only [h.1]
    · have hu := ih hP hp h₀
      have hgp := g_pos (ho p List.mem_cons_self)
      rw [mul_left_comm]
      apply (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hgp.2.le)).trans
      apply mul_le_mul_of_nonneg_right _ (h.2.2.le.trans h.1)
      split
      · exact sub_le_self _ hgp.1.le
      · exact le_rfl

theorem density_factor (N : ℕ) (hz : 3 ≤ z) (hd : P.Nodup)
    (hc : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) (hv : v₀ ≤ v P) :
    classes N * v₀ ≤ V N z := by
  have he : prob N P = V N z := by
    have h := reference_value (N:=N) (q:=1) hd hc
    simpa [primeReference,prob] using h
  rw [←he]
  apply (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
  apply local_factor _ hd (fun p h => ((hc p).mp h).2.1)
  exact (hc _).mpr ⟨by decide,le_rfl,by simpa using hz⟩

private theorem indivisible (hz : 3 ≤ z) (ht : t ∈ rows .first N z) :
    ¬ 2 ∣ N-t ∧ ¬ 3 ∣ N-t ∧ ¬ 3 ∣ t := by
  obtain ⟨hl,hp,_,h53,_,hh⟩ := mem_rows.mp ht
  have hsmall (p : ℕ) (hpr : p.Prime) (hle : p ≤ 3) : ¬ p ∣ N-t := by
    intro h
    have he := hh p (hpr.mem_primeFactors h (by omega))
    exact he.not_ge ((show (p:ℝ) ≤ 3 by exact_mod_cast hle).trans hz)
  exact ⟨hsmall 2 (by decide) (by decide),hsmall 3 (by decide) le_rfl,
    fun h => by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
                have := h53 rfl
                omega⟩

def addr (N x : ℕ) := if 3 ∣ N then x/3 else x/6

private theorem unique_address {x y : ℕ}
    (hx : ¬ 2 ∣ x) (hx' : ¬ 3 ∣ x) (hy : ¬ 2 ∣ y) (hy' : ¬ 3 ∣ y)
    (hx₃ : ¬3 ∣ d*x) (hy₃ : ¬3 ∣ d*y) (ht : ¬3 ∣ t) (hu : ¬3 ∣ u)
    (hxN : t+d*x=N) (hyN : u+d*y=N) (h : addr N x = addr N y) : x=y := by
  have hxx : x%6=1 ∨ x%6=5 := by omega
  have hyy : y%6=1 ∨ y%6=5 := by omega
  unfold addr at h
  by_cases h₃ : 3 ∣ N
  · rw [ite_eq_left h₃,ite_eq_left h₃] at h
    omega
  rw [ite_eq_right h₃,ite_eq_right h₃] at h
  have hh : (d*x)%3 = (d*y)%3 := by omega
  have hn : ¬3 ∣ d := fun hd => hx₃ (dvd_mul_of_dvd_left hd x)
  rw [Nat.mul_mod, Nat.mul_mod d y] at hh
  have hu' : d%3 = 1 ∨ d%3 = 2 := by omega
  rcases hu' with hu'|hu' <;> rw [hu'] at hh <;> omega

theorem mod_six_cap (N : ℕ) (hz : 3 ≤ z) (hd : 0 < d) :
    S .first N z d ≤ ((classes N:ℝ)*((N:ℝ)/d/6 + 1))*(log N/4) := by
  let s := (rows .first N z).filter (fun t => d ∣ N-t)
  have ht (t : ℕ) (h : t ∈ s) : ¬ 2 ∣ (N-t)/d ∧ ¬ 3 ∣ (N-t)/d ∧
      ¬ 3 ∣ d*((N-t)/d) ∧ ¬ 3 ∣ t ∧ t+d*((N-t)/d)=N := by
    obtain ⟨hr,hu⟩ := mem_filter.mp h
    have he := Nat.mul_div_cancel' hu
    obtain ⟨h₂,h₃,h₄⟩ := indivisible hz hr
    rw [he]
    exact ⟨fun he' => h₂ (he ▸ dvd_mul_of_dvd_right he' d),
      fun he' => h₃ (he ▸ dvd_mul_of_dvd_right he' d),
      h₃,h₄,Nat.add_sub_of_le (mem_rows.mp hr).1.le⟩
  have hc : s.card ≤ classes N * (N/d/6+1) := by
    rw [←card_range (classes N * (N/d/6+1))]
    refine card_le_card_of_injOn (fun t => addr N ((N-t)/d)) ?_ ?_
    · intro t h
      have hu := Nat.div_le_div_right (Nat.sub_le N t) (c:=d)
      apply mem_range.mpr
      change addr N ((N-t)/d) < classes N * (N/d/6+1)
      unfold classes addr
      split <;> omega
    · intro t h u h' e
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht t h
      obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅⟩ := ht u h'
      have he := unique_address h₁ h₂ hu₁ hu₂ h₃ hu₃ h₄ hu₄ h₅ hu₅ e
      rw [he] at h₅
      omega
  have hc' : (s.card:ℝ) ≤ (classes N:ℝ)*((N:ℝ)/d/6+1) := by
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add _ le_rfl
    exact (Nat.cast_div_le (α:=ℝ)).trans (by
      rw [Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num))
  unfold S
  rw [← sum_filter]
  calc
    _ ≤ ∑ _t ∈ s, log N/4 := sum_le_sum fun t h => weight_first_cap (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem square_mod_six (hn : 4 ≤ N) (hz : 3 ≤ z) (hp : q.Prime)
    (hv : (classes N:ℝ) * v₀ ≤ V N z) (h₀ : 0 < v₀)
    (hb : log N ≤ b) :
    S .first N z (q^2) ≤
      B .first N z * (b/(4*v₀)) / ((q:ℝ)*((q:ℝ)-1)) + 2 * (log N/4) := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hq₁ : 0 < (q:ℝ)-1 := by linarith
  have hl := log_natCast_nonneg N
  have hc : (classes N:ℝ) ≤ 2 := by unfold classes; split <;> norm_num
  have hh : 0 ≤ b := hl.trans hb
  apply (mod_six_cap N hz (pow_pos hp.pos 2)).trans
  rw [Nat.cast_pow,mul_add,mul_one,add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hc (by positivity))
  apply le_trans _ (div_le_div_of_nonneg_left
    (mul_nonneg (B_pos hn .first z).le (by positivity)) (by positivity)
    (show (q:ℝ)*((q:ℝ)-1) ≤ (q:ℝ)^2 by nlinarith))
  have h' := mul_le_mul hb hv (by positivity) hh
  change _ ≤ ((N:ℝ)*V N z/6) * _ / _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) N),h']

#print axioms square_mod_six
#print axioms density_factor
#print axioms mod_six_cap
end SpectralChen.Intervals.Rows.Quadratic
