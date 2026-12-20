import Second.Early.LowSets
import Second.Early.Data03

noncomputable section
namespace Second.Early
open Finset Real Second.Flow Second.Rows.ActualDensity
open SpectralChen.Resolvent.Finite (prec lower log_bound)
open SpectralChen.Intervals.Rows.Quadratic.Mark
open scoped Classical

theorem low03_4 {z : ℕ} (hl : 40 ≤ z) (hh : z ≤ 41) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 4).map Tick.prime).toFinset := by
  have ha : log (11:ℝ) ≤ (40:ℝ)/16 := by
    have h := log_bound (x:=11) (a:=40) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (41:ℝ)/16 < log (13:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 13) 118
    norm_num at h ⊢
    linarith
  have hl' : (40:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 41 := by exact_mod_cast hh
  have hlow : (11:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (13:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 41/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_5 {z : ℕ} (hl : 42 ≤ z) (hh : z ≤ 45) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 5).map Tick.prime).toFinset := by
  have ha : log (13:ℝ) ≤ (42:ℝ)/16 := by
    have h := log_bound (x:=13) (a:=42) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (45:ℝ)/16 < log (17:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 17) 131
    norm_num at h ⊢
    linarith
  have hl' : (42:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 45 := by exact_mod_cast hh
  have hlow : (13:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (17:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 45/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_6 {z : ℕ} (hl : 46 ≤ z) (hh : z ≤ 47) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 6).map Tick.prime).toFinset := by
  have ha : log (17:ℝ) ≤ (46:ℝ)/16 := by
    have h := log_bound (x:=17) (a:=46) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (47:ℝ)/16 < log (19:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 19) 136
    norm_num at h ⊢
    linarith
  have hl' : (46:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 47 := by exact_mod_cast hh
  have hlow : (17:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (19:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 47/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_7 {z : ℕ} (hl : 48 ≤ z) (hh : z ≤ 50) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 7).map Tick.prime).toFinset := by
  have ha : log (19:ℝ) ≤ (48:ℝ)/16 := by
    have h := log_bound (x:=19) (a:=48) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (50:ℝ)/16 < log (23:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 23) 145
    norm_num at h ⊢
    linarith
  have hl' : (48:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 50 := by exact_mod_cast hh
  have hlow : (19:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (23:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 50/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_8 {z : ℕ} (hl : 51 ≤ z) (hh : z ≤ 53) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 8).map Tick.prime).toFinset := by
  have ha : log (23:ℝ) ≤ (51:ℝ)/16 := by
    have h := log_bound (x:=23) (a:=51) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (53:ℝ)/16 < log (29:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 29) 155
    norm_num at h ⊢
    linarith
  have hl' : (51:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 53 := by exact_mod_cast hh
  have hlow : (23:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (29:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 53/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_9 {z : ℕ} (hl : 54 ≤ z) (hh : z ≤ 54) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 9).map Tick.prime).toFinset := by
  have ha : log (29:ℝ) ≤ (54:ℝ)/16 := by
    have h := log_bound (x:=29) (a:=54) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (54:ℝ)/16 < log (31:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 31) 159
    norm_num at h ⊢
    linarith
  have hl' : (54:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 54 := by exact_mod_cast hh
  have hlow : (29:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (31:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 54/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_10 {z : ℕ} (hl : 55 ≤ z) (hh : z ≤ 57) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 10).map Tick.prime).toFinset := by
  have ha : log (31:ℝ) ≤ (55:ℝ)/16 := by
    have h := log_bound (x:=31) (a:=55) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (57:ℝ)/16 < log (37:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 37) 167
    norm_num at h ⊢
    linarith
  have hl' : (55:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 57 := by exact_mod_cast hh
  have hlow : (31:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (37:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 57/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_11 {z : ℕ} (hl : 58 ≤ z) (hh : z ≤ 59) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 11).map Tick.prime).toFinset := by
  have ha : log (37:ℝ) ≤ (58:ℝ)/16 := by
    have h := log_bound (x:=37) (a:=58) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (59:ℝ)/16 < log (41:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 41) 171
    norm_num at h ⊢
    linarith
  have hl' : (58:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 59 := by exact_mod_cast hh
  have hlow : (37:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (41:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 59/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_12 {z : ℕ} (hl : 60 ≤ z) (hh : z ≤ 60) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 12).map Tick.prime).toFinset := by
  have ha : log (41:ℝ) ≤ (60:ℝ)/16 := by
    have h := log_bound (x:=41) (a:=60) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (60:ℝ)/16 < log (43:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 43) 174
    norm_num at h ⊢
    linarith
  have hl' : (60:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 60 := by exact_mod_cast hh
  have hlow : (41:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (43:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 60/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_13 {z : ℕ} (hl : 61 ≤ z) (hh : z ≤ 61) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 13).map Tick.prime).toFinset := by
  have ha : log (43:ℝ) ≤ (61:ℝ)/16 := by
    have h := log_bound (x:=43) (a:=61) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (61:ℝ)/16 < log (47:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 47) 178
    norm_num at h ⊢
    linarith
  have hl' : (61:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 61 := by exact_mod_cast hh
  have hlow : (43:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (47:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 61/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_14 {z : ℕ} (hl : 62 ≤ z) (hh : z ≤ 63) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 14).map Tick.prime).toFinset := by
  have ha : log (47:ℝ) ≤ (62:ℝ)/16 := by
    have h := log_bound (x:=47) (a:=62) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (63:ℝ)/16 < log (53:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 53) 183
    norm_num at h ⊢
    linarith
  have hl' : (62:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 63 := by exact_mod_cast hh
  have hlow : (47:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (53:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 63/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_15 {z : ℕ} (hl : 64 ≤ z) (hh : z ≤ 65) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 15).map Tick.prime).toFinset := by
  have ha : log (53:ℝ) ≤ (64:ℝ)/16 := by
    have h := log_bound (x:=53) (a:=64) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (65:ℝ)/16 < log (59:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 59) 188
    norm_num at h ⊢
    linarith
  have hl' : (64:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 65 := by exact_mod_cast hh
  have hlow : (53:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (59:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 65/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_17 {z : ℕ} (hl : 66 ≤ z) (hh : z ≤ 67) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 17).map Tick.prime).toFinset := by
  have ha : log (61:ℝ) ≤ (66:ℝ)/16 := by
    have h := log_bound (x:=61) (a:=66) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (67:ℝ)/16 < log (67:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 67) 194
    norm_num at h ⊢
    linarith
  have hl' : (66:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 67 := by exact_mod_cast hh
  have hlow : (61:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (67:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 67/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_18 {z : ℕ} (hl : 68 ≤ z) (hh : z ≤ 68) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 18).map Tick.prime).toFinset := by
  have ha : log (67:ℝ) ≤ (68:ℝ)/16 := by
    have h := log_bound (x:=67) (a:=68) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (68:ℝ)/16 < log (71:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 71) 197
    norm_num at h ⊢
    linarith
  have hl' : (68:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 68 := by exact_mod_cast hh
  have hlow : (67:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (71:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 68/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low03_20 {z : ℕ} (hl : 69 ≤ z) (hh : z ≤ 69) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take 20).map Tick.prime).toFinset := by
  have ha : log (73:ℝ) ≤ (69:ℝ)/16 := by
    have h := log_bound (x:=73) (a:=69) (b:=16) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hb : (69:ℝ)/16 < log (79:ℝ) := by
    have h := log_lower (by norm_num : (0:ℝ) < 79) 202
    norm_num at h ⊢
    linarith
  have hl' : (69:ℝ) ≤ z := by exact_mod_cast hl
  have hh' : (z:ℝ) ≤ 69 := by exact_mod_cast hh
  have hlow : (73:ℝ) ≤ exp ((z:ℝ)/16) :=
    (log_le_iff_le_exp (by norm_num)).mp (ha.trans (by linarith))
  have hhi : exp ((z:ℝ)/16) < (79:ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mp ((show (z:ℝ)/16 ≤ 69/16 by linarith).trans_lt hb)
  rw [lowPrimes_between hlow hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

def count03 (z : ℕ) : ℕ := if z ≤ 41 then 4 else if z ≤ 45 then 5 else if z ≤ 47 then 6 else if z ≤ 50 then 7 else if z ≤ 53 then 8 else if z ≤ 54 then 9 else if z ≤ 57 then 10 else if z ≤ 59 then 11 else if z ≤ 60 then 12 else if z ≤ 61 then 13 else if z ≤ 63 then 14 else if z ≤ 65 then 15 else if z ≤ 67 then 17 else if z ≤ 68 then 18 else 20

theorem low03_complete {z : ℕ} (hl : 40 ≤ z) (hh : z ≤ 69) :
    lowPrimes ((z:ℝ)/16)=((ticks03.take (count03 z)).map Tick.prime).toFinset := by
  interval_cases z
  · change lowPrimes ((40:ℝ)/16)=((ticks03.take 4).map Tick.prime).toFinset
    exact low03_4 (z:=40) (by decide) (by decide)
  · change lowPrimes ((41:ℝ)/16)=((ticks03.take 4).map Tick.prime).toFinset
    exact low03_4 (z:=41) (by decide) (by decide)
  · change lowPrimes ((42:ℝ)/16)=((ticks03.take 5).map Tick.prime).toFinset
    exact low03_5 (z:=42) (by decide) (by decide)
  · change lowPrimes ((43:ℝ)/16)=((ticks03.take 5).map Tick.prime).toFinset
    exact low03_5 (z:=43) (by decide) (by decide)
  · change lowPrimes ((44:ℝ)/16)=((ticks03.take 5).map Tick.prime).toFinset
    exact low03_5 (z:=44) (by decide) (by decide)
  · change lowPrimes ((45:ℝ)/16)=((ticks03.take 5).map Tick.prime).toFinset
    exact low03_5 (z:=45) (by decide) (by decide)
  · change lowPrimes ((46:ℝ)/16)=((ticks03.take 6).map Tick.prime).toFinset
    exact low03_6 (z:=46) (by decide) (by decide)
  · change lowPrimes ((47:ℝ)/16)=((ticks03.take 6).map Tick.prime).toFinset
    exact low03_6 (z:=47) (by decide) (by decide)
  · change lowPrimes ((48:ℝ)/16)=((ticks03.take 7).map Tick.prime).toFinset
    exact low03_7 (z:=48) (by decide) (by decide)
  · change lowPrimes ((49:ℝ)/16)=((ticks03.take 7).map Tick.prime).toFinset
    exact low03_7 (z:=49) (by decide) (by decide)
  · change lowPrimes ((50:ℝ)/16)=((ticks03.take 7).map Tick.prime).toFinset
    exact low03_7 (z:=50) (by decide) (by decide)
  · change lowPrimes ((51:ℝ)/16)=((ticks03.take 8).map Tick.prime).toFinset
    exact low03_8 (z:=51) (by decide) (by decide)
  · change lowPrimes ((52:ℝ)/16)=((ticks03.take 8).map Tick.prime).toFinset
    exact low03_8 (z:=52) (by decide) (by decide)
  · change lowPrimes ((53:ℝ)/16)=((ticks03.take 8).map Tick.prime).toFinset
    exact low03_8 (z:=53) (by decide) (by decide)
  · change lowPrimes ((54:ℝ)/16)=((ticks03.take 9).map Tick.prime).toFinset
    exact low03_9 (z:=54) (by decide) (by decide)
  · change lowPrimes ((55:ℝ)/16)=((ticks03.take 10).map Tick.prime).toFinset
    exact low03_10 (z:=55) (by decide) (by decide)
  · change lowPrimes ((56:ℝ)/16)=((ticks03.take 10).map Tick.prime).toFinset
    exact low03_10 (z:=56) (by decide) (by decide)
  · change lowPrimes ((57:ℝ)/16)=((ticks03.take 10).map Tick.prime).toFinset
    exact low03_10 (z:=57) (by decide) (by decide)
  · change lowPrimes ((58:ℝ)/16)=((ticks03.take 11).map Tick.prime).toFinset
    exact low03_11 (z:=58) (by decide) (by decide)
  · change lowPrimes ((59:ℝ)/16)=((ticks03.take 11).map Tick.prime).toFinset
    exact low03_11 (z:=59) (by decide) (by decide)
  · change lowPrimes ((60:ℝ)/16)=((ticks03.take 12).map Tick.prime).toFinset
    exact low03_12 (z:=60) (by decide) (by decide)
  · change lowPrimes ((61:ℝ)/16)=((ticks03.take 13).map Tick.prime).toFinset
    exact low03_13 (z:=61) (by decide) (by decide)
  · change lowPrimes ((62:ℝ)/16)=((ticks03.take 14).map Tick.prime).toFinset
    exact low03_14 (z:=62) (by decide) (by decide)
  · change lowPrimes ((63:ℝ)/16)=((ticks03.take 14).map Tick.prime).toFinset
    exact low03_14 (z:=63) (by decide) (by decide)
  · change lowPrimes ((64:ℝ)/16)=((ticks03.take 15).map Tick.prime).toFinset
    exact low03_15 (z:=64) (by decide) (by decide)
  · change lowPrimes ((65:ℝ)/16)=((ticks03.take 15).map Tick.prime).toFinset
    exact low03_15 (z:=65) (by decide) (by decide)
  · change lowPrimes ((66:ℝ)/16)=((ticks03.take 17).map Tick.prime).toFinset
    exact low03_17 (z:=66) (by decide) (by decide)
  · change lowPrimes ((67:ℝ)/16)=((ticks03.take 17).map Tick.prime).toFinset
    exact low03_17 (z:=67) (by decide) (by decide)
  · change lowPrimes ((68:ℝ)/16)=((ticks03.take 18).map Tick.prime).toFinset
    exact low03_18 (z:=68) (by decide) (by decide)
  · change lowPrimes ((69:ℝ)/16)=((ticks03.take 20).map Tick.prime).toFinset
    exact low03_20 (z:=69) (by decide) (by decide)

end Second.Early


