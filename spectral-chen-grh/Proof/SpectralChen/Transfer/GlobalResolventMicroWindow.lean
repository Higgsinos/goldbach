import SpectralChen.Transfer.GlobalResolventMicroRateData

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Finset
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)

variable {p : Row} {P : List ℕ} {N u : ℕ} {c : Ordered.Cell} {M x : ℝ}

def margins (p : Row) := 11600 ≤ p.lo ∧ p.hi ≤ 17200 ∧ 20*p.hi ≤ 21*p.lo ∧
  40 ≤ p.iz ∧ p.iz ≤ 69 ∧ p.iz+1 ≤ p.iy ∧ 25 ∣ p.hi ∧
  (13200 ≤ p.lo ∨ p.iz ≤ 62)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem margins_ok (hp : p ∈ Ordered.Micro.current) : margins p := by
  have h : Ordered.Micro.current.all (fun a => decide (11600 ≤ a.lo ∧ a.hi ≤ 17200 ∧
    20*a.hi ≤ 21*a.lo ∧ 40 ≤ a.iz ∧ a.iz ≤ 69 ∧ a.iz+1 ≤ a.iy ∧ 25 ∣ a.hi ∧
    (13200 ≤ a.lo ∨ a.iz ≤ 62))) = true := by decide +kernel
  unfold margins
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem prob_scale (hd : P.Nodup) (ho : ∀ r ∈ P, 3 ≤ r)
    (h3 : 3 ∈ P) (hN : 3 ∣ N) : 2*v P ≤ prob N P := by
  induction P with
  | nil => simp at h3
  | cons q P ih =>
    have hd' := (List.nodup_cons.mp hd).2
    have hu := fun p hp => ho p (List.mem_cons_of_mem q hp)
    rw [v,prob_cons hd]
    rcases List.mem_cons.mp h3 with hq|hm
    · subst q
      rw [ite_eq_left hN,one_mul]
      have hv := (prob_range (N:=N) hd' hu).1
      norm_num [g] at *
      linarith only [hv]
    · have hg := g_pos (ho q List.mem_cons_self)
      have h₀ := mul_le_mul_of_nonneg_left (ih hd' hu hm) (sub_nonneg.mpr hg.2.le)
      rw [mul_left_comm] at h₀
      apply h₀.trans
      have hv := prob_range (N:=N) hd' hu
      exact mul_le_mul_of_nonneg_right (by split <;> linarith only [hg.1]) (hv.2.2.le.trans hv.1)

theorem prob_match (hd : P.Nodup) (hv : ∀ r, r ∈ P ↔ r.Prime ∧ 3 ≤ r ∧ (r:ℝ) ≤ c.z)
    (hN : u.Coprime (2*Cell.P c.z)) : prob (N*u) P = prob N P := by
  have he : P.toFinset.filter (fun p => ¬ p ∣ N*u) = P.toFinset.filter (fun p => ¬p ∣ N) := by
    ext p
    by_cases hp : p ∈ P
    · obtain ⟨hp',ho,hz⟩ := (hv p).mp hp
      have h : p ∣ Cell.P c.z := Finset.dvd_prod_of_mem (fun x : ℕ => x) (s:=Cell.primes c.z)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz)),hp',ho⟩)
      have hc := hp'.coprime_iff_not_dvd.mp ((hN.of_dvd_right (dvd_mul_of_dvd_right h 2)).symm)
      simp [hp'.dvd_mul,hc]
    · simp [hp]
  rw [prob,prob,independent_mask hd,independent_mask hd,he]

theorem Input.root_value (h : Input c N P (V N c.z / v P) M)
    (hn : 4 ≤ N) (ht : log N ≤ c.b) (hb : c.b ≤ 43) (hz : c.z ≤ 240)
    (ho : 33 ≤ log N ∨ c.z ≤ 53)
    (hs : ∀ q ∈ P, (q:ℝ) ≤ c.z)
    (hV : 1/7 ≤ V N c.z)
    (hr : reflection c N (prefixMask N P) ≤ (V N c.z / v P)*v P*M*x) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤ 1/10^8 + M*x := by
  let F := fun u => prefixMask N P (residue N u)
  let D := if c.z ≤ 53 then (0:ℝ) else c.z
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u P []
  have ht' : c.Target N D F := by
    intro t hm hy _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    have hy' : c.z < (t:ℝ) := by
      unfold D at hy
      split at hy
      · exact lt_of_le_of_lt (by assumption) (by exact_mod_cast hrow.2.2.2.1 rfl)
      · exact hy
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact hy'.not_ge (hpt ▸ hs p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hP := (prob_range (N:=N) h.nodup (fun q hq => (h.primes q hq).2)).2.2
  rw [reflection_eq,div_mul_cancel₀ _ hP.ne'] at hr
  have hD : 0 ≤ D := by unfold D; split; exact le_rfl; exact (exp_pos _).le
  have hh := c.nonnegative_test ht hD hpos ht'
  apply (div_le_div_of_nonneg_right hh (B_pos hn _ _).le).trans
  rw [add_div]
  apply add_le_add
  · rw [div_le_iff₀ (B_pos hn _ _)]
    unfold D
    split
    · rw [mul_zero]
      exact mul_nonneg (by norm_num) (B_pos hn _ _).le
    · rename_i hl
      have he : 100000000000000 ≤ (N:ℝ) := by
        have hlog := log_bound (a:=33) (b:=1) (x:=100000000000000) (by decide)
          (by decide) (by decide +kernel)
        norm_num at hlog
        exact (log_le_log_iff (by norm_num) hN).mp (hlog.trans (ho.resolve_right hl))
      rw [B]
      have hu := mul_le_mul hb hz (exp_pos _).le (by norm_num)
      linarith only [hu,he,mul_le_mul_of_nonneg_left hV hN.le]
  · rw [B]
    rw [show (N:ℝ)*V N c.z/6=(N:ℝ)/6*V N c.z by ring]
    rw [← div_div,div_le_iff₀ hv]
    exact hr.trans_eq (by ring)

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Input.root_value
