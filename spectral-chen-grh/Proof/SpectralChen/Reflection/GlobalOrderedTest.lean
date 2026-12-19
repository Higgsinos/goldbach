import SpectralChen.Reflection.GlobalOrderedReflection
import SpectralChen.Characters.GlobalCharacterProjection

/-! Equations (T1) and (F1) at one N. Test functions here act on u=qrs. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real Fourier.Signed
open scoped Classical
variable (c : Cell) {N : ℕ} {D ξ a M : ℝ} {F : ℕ → ℝ}

def Target (N : ℕ) (D : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ t ∈ rows .first N c.z, D < (t:ℝ) → 0 < triples c.y (N-t) → F (N-t) = 1

theorem nonnegative_test (hl : log N ≤ c.b) (hD : 0 ≤ D)
    (hF : ∀ u, 0 ≤ F u) (ht : c.Target N D F) :
    tripleWeight .first N c.z c.y ≤ c.b * D + c.L N F := by
  refine le_trans ?_ (add_le_add (c.small_rows hD N) (c.sum_mass hF N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t h => ?_
  by_cases hs : (t:ℝ) ≤ D
  · rw [ite_eq_left hs]
    exact (c.charge_small hl h).trans
      (le_add_of_nonneg_right (mul_nonneg (c.mass_nonneg _ _) (hF _)))
  rw [ite_eq_right hs,zero_add]
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.mass_nonneg _ _) (hF _)
  rw [ht t h (not_le.mp hs) hp,mul_one]
  exact c.charge_le hl h

def negative (F : ℕ → ℝ) (u : ℕ) := max (-F u) 0

theorem T1 (hl : log N ≤ c.b) (hD : 0 ≤ D) (ht : c.Target N D F) :
    tripleWeight .first N c.z c.y ≤ c.b * D + c.L N F + c.L N (negative F) := by
  have hF : ∀ u, 0 ≤ F u + negative F u := fun u => by
    unfold negative
    linarith [le_max_left (-F u) 0]
  have hh : c.Target N D (fun u => F u + negative F u) := by
    intro t h hs hp
    simp [negative,ht t h hs hp]
  simpa only [L,mul_add,sum_add_distrib,add_assoc] using c.nonnegative_test hl hD hF hh

def primes (D : ℝ) := (range (⌊D⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ 3 ≤ p

def avoid (N : ℕ) (D : ℝ) (u : ℕ) : ℝ :=
  if Fourier.Signed.hits (primes D) N u = 0 then 1 else 0

theorem no_hit {t : ℕ} (hp : t.Prime) (hn : t ≤ N) (hs : D < (t:ℝ)) :
    Fourier.Signed.hits (primes D) N (N-t) = 0 := by
  by_contra he
  obtain ⟨p,h⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨hm,hh⟩ := mem_filter.mp h
  obtain ⟨hr,hp',_⟩ := mem_filter.mp hm
  rw [hit,ZMod.natCast_eq_natCast_iff] at hh
  have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N t)).mp hh.symm
  rw [Nat.sub_sub_self hn] at hd
  have hpt := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd
  have hl := Nat.lt_succ_iff.mp (mem_range.mp hr)
  by_cases hD : 0 ≤ D
  · exact hs.not_ge (hpt ▸ (Nat.le_floor_iff hD).mp hl)
  rw [Nat.floor_of_nonpos (not_le.mp hD).le] at hl
  exact hp'.ne_zero (Nat.eq_zero_of_le_zero hl)

theorem avoid_target (N : ℕ) (D : ℝ) : c.Target N D (avoid N D) := by
  intro t h hs _
  obtain ⟨hn,hp,_⟩ := mem_rows.mp h
  exact ite_eq_left (no_hit hp hn.le hs)

def μ (N : ℕ) (M : ℝ) (F : ℕ → ℝ) := c.L N F / ((N:ℝ)/6 * M)

theorem F1 (hn : 4 ≤ N) (ha : a ≤ log N) (hl : log N ≤ c.b) (hM : 0 < M) (ξ : ℝ) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      6*c.b*exp (ξ-a) / V N c.z + M*c.μ N M (avoid N (exp ξ)) / V N c.z := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hv := V_pos N c.z
  have h := c.nonnegative_test hl (exp_pos ξ).le
    (fun u => by unfold avoid; split <;> norm_num) (c.avoid_target N (exp ξ))
  refine (div_le_div_of_nonneg_right h (B_pos hn _ _).le).trans ?_
  rw [add_div]
  apply add_le_add
  · have he : exp a ≤ N := (le_log_iff_exp_le hn').mp ha
    rw [B,exp_sub]
    have := c.bpos
    field_simp
    exact he
  · rw [B,μ]
    apply le_of_eq
    field_simp

end SpectralChen.Intervals.Rows.Ordered.Cell
