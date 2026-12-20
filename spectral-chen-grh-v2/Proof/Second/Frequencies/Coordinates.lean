import Second.Frequencies.Measurement
import Second.Rows.Geometry

/-! # Alternating pair coordinates on an integer

The amplitude on the exterior square is read through its one-column
polar decomposition. The column has norm squared D, with a single
nonzero singular value when D > 0. -/
noncomputable section
namespace Second.Frequencies

open Finset Real Second.Rows
variable {N n : ℕ} {Z T M Y θ : ℝ}

theorem unit_energy_card (S : Finset ℕ) (t : ℕ → ℝ) :
    pairEnergy S (fun _ => 1) t ≤ S.card * ((S.card : ℝ)-1) / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ _i ∈ S, ((S.card:ℝ)-1) := by
      apply sum_le_sum
      intro i hi
      rw [← add_sum_erase _ _ hi]
      simp only [sub_self,skew_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_zero,zero_add,one_mul]
      calc
        _ ≤ ∑ _j ∈ S.erase i, (1:ℝ) := sum_le_sum fun _ _ => skew_sq_le_one _
        _ = _ := by simp [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩)]
    _ = _ := by simp; ring

theorem active_subset (hn : 0 < n) (hTM : T ≤ M) :
    ((trueWindow N Z T).filter fun p => p ∣ n) ⊆ bandC n Z M := by
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := true_band hp
  exact mem_filter.mpr ⟨(true_prime hp).mem_primeFactors hd hn.ne',hl,hu.trans hTM⟩

def activeSignal (N : ℕ) (Z T : ℝ) (n : ℕ) : ℝ :=
  if 0 < n then signal (trueWindow N Z T) (rotation Z T) n else 0

theorem activeSignal_nonneg (N : ℕ) (Z T : ℝ) (n : ℕ) : 0 ≤ activeSignal N Z T n := by
  unfold activeSignal
  split
  · exact signal_nonneg _ _ _
  · exact le_rfl

theorem activeSignal_small (N : ℕ) (hTM : T ≤ M) (h : ellC n Z M ≤ 1) :
    activeSignal N Z T n = 0 := by
  refine le_antisymm ?_ (activeSignal_nonneg _ _ _ _)
  unfold activeSignal
  split
  next hn =>
    have hc := (card_le_card (active_subset (N:=N) hn hTM)).trans h
    refine (unit_energy_card _ _).trans ?_
    have hcr : (((trueWindow N Z T).filter fun p => p ∣ n).card:ℝ) ≤ 1 := by exact_mod_cast hc
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hcr)) (by norm_num)
  · exact le_rfl

theorem activeSignal_two (N : ℕ) (hTM : T ≤ M) (h : ellC n Z M = 2) :
    activeSignal N Z T n ≤ 1 := by
  unfold activeSignal
  split
  next hn =>
    have hc := (card_le_card (active_subset (N:=N) hn hTM)).trans h.le
    refine (unit_energy_card _ _).trans ?_
    have hcr : (((trueWindow N Z T).filter fun p => p ∣ n).card:ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith [Nat.cast_nonneg (α:=ℝ) ((trueWindow N Z T).filter fun p => p ∣ n).card]
  · exact zero_le_one

theorem activeSignal_dim (hn : n ≤ N) (hZ : 0 ≤ Z) (hZT : Z ≤ T)
    (hsize : log N < 13*Z) :
    activeSignal N Z T n ≤ 37/108*12^2 := by
  by_cases h : 2 ≤ n
  · simp only [activeSignal, show 0 < n by omega, ↓reduceIte]
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    apply signal_dimension
    apply window_factor_card h hZ hZT ((log_le_log hpos (Nat.cast_le.mpr hn)).trans_lt hsize)
    intro q hq
    obtain ⟨hp,hdiv⟩ := mem_filter.mp hq
    exact ⟨true_prime hp,hdiv,(mem_filter.mp hp).1⟩
  · have hz : ellC n Z T ≤ 1 := by
      interval_cases n <;> simp [ellC,bandC]
    rw [activeSignal_small N le_rfl hz]
    norm_num

theorem activeSignal_cap (hn : n ≤ N) (hZ : 0 ≤ Z) (hZT : Z ≤ T)
    (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    deltaSq θ * activeSignal N Z T n ≤ 896/1000 := by
  have hd : deltaSq θ ≤ 8*θ := by
    unfold deltaSq
    exact div_le_self (by positivity) (by linarith)
  refine (mul_le_mul hd (activeSignal_dim hn hZ hZT hsize)
    (activeSignal_nonneg _ _ _ _) (by positivity)).trans ?_
  linarith

def highMode (hn : n ≤ N) (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (Y : ℝ)
    (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    ModeRow n Z M Y θ where
  indices := {0}
  freqSq := fun _ => activeSignal N Z T n
  mass_nonneg := fun _ _ => activeSignal_nonneg _ _ _ _
  capC := by simpa only [pairMass,sum_singleton] using activeSignal_cap hn hZ hZT hsize ht hu
  smallC := by
    intro h
    simpa only [pairMass,sum_singleton] using activeSignal_small N hTM h
  pairC := by
    intro h
    simpa only [pairMass,sum_singleton] using activeSignal_two N hTM h
  massB := 0
  massB_nonneg := le_rfl
  capB := by norm_num
  massB_bound := by norm_num
  smallB := fun _ => rfl
  pairB := fun _ => Or.inl rfl

@[simp] theorem highMode_DC (hn : n ≤ N) (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (Y : ℝ)
    (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    (highMode hn hZ hZT hTM Y hsize ht hu).DC = activeSignal N Z T n := by
  simp [ModeRow.DC,highMode,pairMass]

end Second.Frequencies
#print axioms Second.Frequencies.highMode_DC

