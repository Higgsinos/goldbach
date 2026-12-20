import Second.Frames.CompactHarmonicNorm
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Integer parametrization of every squarefree column, with directed
individual logarithm, square-root and rational moment estimates. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Resolvent.Finite (lower prec log_bound floor_le)

abbrev middleScale : ℕ := 1000000000000

def eligibleInteger (n : ℕ) : Prop := 0<n ∧ Squarefree n ∧ n.Coprime 30
instance (n : ℕ) : Decidable (eligibleInteger n) := by unfold eligibleInteger; infer_instance

def colDen (n : ℕ) : ℕ := ∏ p∈n.primeFactors,(p-2)

def traceInt (n : ℕ) : ℕ := if eligibleInteger n then middleScale/colDen n else 0

def fullInt (n : ℕ) : ℕ := if eligibleInteger n then middleScale*n.totient/colDen n+1 else 0

def halfInt (n : ℕ) : ℕ := if eligibleInteger n then
  middleScale^2*n.totient/(colDen n*Nat.sqrt (middleScale^2*n))+1 else 0

def logCheck (n a : ℕ) : Prop := n*prec≤ lower a middleScale
instance (n a : ℕ) : Decidable (logCheck n a) := by unfold logCheck; infer_instance

theorem logCheck_real {n a : ℕ} (hn : 0<n) (ha : logCheck n a) : log n≤(a:ℝ)/middleScale :=
  log_bound hn (by decide) ha

theorem eligibleInteger_pos {n : ℕ} (hn : eligibleInteger n) : 0<colDen n := by
  unfold colDen
  apply Nat.pos_of_ne_zero
  refine (prod_ne_zero_iff (s:=n.primeFactors) (f:=fun p:ℕ=>p-2)).mpr ?_
  intro p hp
  obtain ⟨hpr,hd,_⟩:=Nat.mem_primeFactors.mp hp
  have h1 := hn.2.2.of_dvd_left hd
  have h2 := hpr.two_le
  by_contra! hh
  have h : p=2 := by omega
  exact (hpr.coprime_iff_not_dvd.mp h1) (h ▸ (by decide : 2∣30))

theorem level_colDen {K N U : ℕ} {d : Finset ℕ} (hd : d∈labels K N U) :
    labelWeight d=1/(colDen (level d):ℝ) := by
  rw [labelWeight_prod hd]
  unfold colDen
  have he : (level d).primeFactors=d := Nat.primeFactors_prod (fun p hp=>(prime_mem_label hd hp).1)
  rw [he,Nat.cast_prod]
  rw [one_div,←prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (by have hh:=(prime_mem_label hd hp).2.1; omega)]
  simp [one_div]

theorem label_eligibleInteger {K N U : ℕ} {d : Finset ℕ} (h3 : 3∣K) (h5 : 5∣K)
    (hd : d∈labels K N U) : eligibleInteger (level d) := by
  refine ⟨label_level_pos hd,?_,label_coprime30 h3 h5 hd⟩
  have h:=Nat.squarefree_prod_primeFactors (level d)
  have he : (level d).primeFactors=d := Nat.primeFactors_prod (fun p hp=>(prime_mem_label hd hp).1)
  rw [he] at h
  exact h

theorem traceInt_lower {n : ℕ} (hn : eligibleInteger n) : (traceInt n:ℝ)/middleScale≤1/(colDen n:ℝ) := by
  rw [traceInt,ite_eq_left hn]
  have h := floor_le (a:=middleScale) (eligibleInteger_pos hn)
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤ middleScale)).trans_eq ?_
  field_simp [show (middleScale:ℝ)≠0 by norm_num,show (colDen n:ℝ)≠0 by exact_mod_cast (eligibleInteger_pos hn).ne']

theorem ceilNat_upper {a b : ℕ} (hb : 0<b) : (a:ℝ)/b≤((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  have h : a<(a/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

theorem fullInt_upper {n : ℕ} (hn : eligibleInteger n) : (n.totient:ℝ)/(colDen n:ℝ)≤(fullInt n:ℝ)/middleScale := by
  rw [fullInt,ite_eq_left hn]
  have h:=ceilNat_upper (a:=middleScale*n.totient) (eligibleInteger_pos hn)
  have hh := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤ middleScale)
  calc
    _ = ((middleScale*n.totient:ℕ):ℝ)/(colDen n:ℝ)/middleScale := by
      push_cast
      field_simp [show (middleScale:ℝ)≠0 by norm_num,show (colDen n:ℝ)≠0 by exact_mod_cast (eligibleInteger_pos hn).ne']
    _ ≤ _ := hh

theorem halfInt_upper {n : ℕ} (hn : eligibleInteger n) : (n.totient:ℝ)/(colDen n:ℝ)/√(n:ℝ)≤(halfInt n:ℝ)/middleScale := by
  rw [halfInt,ite_eq_left hn]
  let s:=Nat.sqrt (middleScale^2*n)
  have hn0 := hn.1
  have hs0 : 0<s := Nat.sqrt_pos.mpr (by positivity : 0 < middleScale^2*n)
  have hs : (s:ℝ)≤ middleScale*√(n:ℝ) := by
    have h := Nat.sqrt_le' (middleScale^2*n)
    change s^2≤ middleScale^2*n at h
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast h
  have hden := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (colDen n))
  have hb : 0<colDen n*s := Nat.mul_pos (eligibleInteger_pos hn) hs0
  have ht := ceilNat_upper (a:=middleScale^2*n.totient) hb
  have ht' : (middleScale:ℝ)^2*n.totient/((colDen n:ℝ)*(s:ℝ))≤((middleScale^2*n.totient/(colDen n*s)+1:ℕ):ℝ) := by
    exact_mod_cast ht
  have hh : 0<((colDen n:ℝ)*(s:ℝ)) := by exact_mod_cast hb
  have h1:=div_le_div_of_nonneg_left (show 0≤(middleScale:ℝ)^2*n.totient by positivity) hh hden
  have h2:=div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ)≤ middleScale)
  have he : (n.totient:ℝ)/(colDen n:ℝ)/√(n:ℝ)=(middleScale:ℝ)^2*n.totient/((colDen n:ℝ)*(middleScale*√(n:ℝ)))/middleScale := by
    field_simp [show (middleScale:ℝ)≠0 by norm_num,show (colDen n:ℝ)≠0 by exact_mod_cast (eligibleInteger_pos hn).ne',show √(n:ℝ)≠0 by positivity]
  rw [he]
  exact h2.trans (div_le_div_of_nonneg_right ht' (by norm_num : (0:ℝ)≤ middleScale))

end
end Second.Frames

