import Second.Early.Grid
import Second.Flow.ParameterBounds
import SpectralChen.Clocks.GlobalLaneTables

/-! Fixed-point replay of the early singleton clock. The source offer
contains only the whole supported primitive block and a directed
exponential majorant. -/
noncomputable section
namespace Second.Early

open Second.Flow
open Finset Real
open scoped Classical
open SpectralChen.Resolvent.Finite (prec lower lower_le log_bound expUnit expUnit_pos)
open SpectralChen.Lanes (lane)

structure Config where
  H : ℕ
  k : ℕ
  marked : Bool
  centerMilli : ℕ
  cutoff : ℕ
  limit : ℕ
  fast : ℕ
  deriving Repr

namespace Config

def realH (c : Config) : ℝ := 2*(c.H:ℝ)/c.k
def realCenter (c : Config) : ℝ :=
  if c.marked then -(c.centerMilli:ℝ)/1000 else (c.centerMilli:ℝ)/1000

def fastValid (c : Config) : Prop :=
  ∀ i ≤ c.H, exp (-(i:ℝ)/c.k) ≤ lane c.fast i/(expUnit:ℝ)

def cap : AffineNat := ⟨ceilNat (10005*priceScale) 10000,0⟩

def sourceNumerator (c : Config) (n gate i : ℕ) : ℕ :=
  let q := 50000*(2*max c.cutoff (c.H-i)+gate)
  let w := 193*c.centerMilli*2*c.k
  100001*6*priceScale*2^n*(if c.marked then q-w else q+w)*lane c.fast i

def sourcePrice (c : Config) (n gate i : ℕ) : AffineNat :=
  ⟨0,ceilNat (c.sourceNumerator n gate i) (100000*193000*2*c.k*expUnit)⟩

def offer (c : Config) (n gate : ℕ) (i : ℕ) : Option AffineNat :=
  if n ≤ c.limit ∧ gate ≤ i then some (c.sourcePrice n gate i) else none

def initial (c : Config) : Grid c.H :=
  Grid.ofFn c.H (fun b i => if b then cap.choose (c.sourcePrice 0 0 i) else c.sourcePrice 0 0 i)

end Config

structure Tick where
  prime : ℕ
  shift : ℕ
  gate : ℕ
  deriving Repr

def flowNum : ℕ := 997800
def flowDen : ℕ := 1000000

def flowU : ℝ := (flowNum:ℝ)/flowDen

def Tick.alpha (p : Tick) : ℕ := ceilNat (priceScale*flowDen) (flowNum*(p.prime-2))
def Tick.beta (p : Tick) (k : ℕ) : ℕ :=
  ceilNat (priceScale*prec*(flowDen+flowNum*(p.prime-2))) (flowDen*lower p.shift k)

def Tick.valid (t : Tick) (k : ℕ) : Prop :=
  3 ≤ t.prime ∧ 0 < t.shift ∧ t.prime*prec ≤ lower t.shift k ∧ t.beta k ≤ priceScale

def Config.step (c : Config) (n : ℕ) (tick : Tick) (g : Grid c.H) : Grid c.H :=
  (g.advance tick.shift tick.alpha (tick.beta c.k) Config.cap).offer (fun _ i => c.offer n tick.gate i)

def Config.replay (c : Config) : ℕ → List Tick → Grid c.H → Grid c.H
  | _, [], g => g
  | n, t::ts, g => c.replay (n+1) ts (c.step (n+1) t g)

def Config.profile (c : Config) (ticks : List Tick) : Grid c.H :=
  c.replay 0 ticks c.initial

theorem flowU_range : 0 < flowU ∧ flowU < 1 := by norm_num [flowU,flowNum,flowDen]

theorem tick_alpha_bound {t : Tick} (ht : 3 ≤ t.prime) :
    (((t.prime:ℝ)-2)⁻¹/flowU) ≤ t.alpha/(priceScale:ℝ) := by
  have hden : 0 < flowNum*(t.prime-2) := Nat.mul_pos (by norm_num [flowNum]) (by omega)
  have h := ceilNat_le_real (priceScale*flowDen) (flowNum*(t.prime-2)) hden
  have ht' : 2 ≤ t.prime := by omega
  push_cast [Nat.cast_sub ht'] at h
  have hscale := priceScale_real_pos
  unfold Tick.alpha flowU
  apply (le_div_iff₀ hscale).2
  exact (show ((↑t.prime:ℝ)-2)⁻¹/((flowNum:ℝ)/flowDen)*priceScale =
    priceScale*flowDen/(flowNum*((t.prime:ℝ)-2)) by
      have hn : (flowNum:ℝ) ≠ 0 := by norm_num [flowNum]
      have hw : (flowDen:ℝ) ≠ 0 := by norm_num [flowDen]
      have htp : (3:ℝ) ≤ t.prime := by exact_mod_cast ht
      have hp : (t.prime:ℝ)-2 ≠ 0 := by linarith
      field_simp [hn,hw,hp]
      <;> ring).le.trans h

theorem tick_beta_bound {t : Tick} {k : ℕ} (hk : 0 < k) (ht : t.valid k) :
    (1+flowU*((t.prime:ℝ)-2))*exp (-(t.shift:ℝ)/k) ≤ t.beta k/(priceScale:ℝ) := by
  obtain ⟨hp,hj,hlog,hbeta⟩ := ht
  have hlow : 0 < lower t.shift k := lt_of_lt_of_le (Nat.mul_pos (by omega) (by norm_num [prec])) hlog
  have hlower : (0:ℝ) < lower t.shift k := by exact_mod_cast hlow
  have hh := lower_le t.shift hk
  have hE : exp (-(t.shift:ℝ)/k) ≤ prec/(lower t.shift k:ℝ) := by
    rw [show -(t.shift:ℝ)/k = -((t.shift:ℝ)/k) by ring,exp_neg]
    rw [← one_div]
    exact (div_le_div_iff₀ (exp_pos _) hlower).2 (by simpa using hh)
  have ha : 0 ≤ 1+flowU*((t.prime:ℝ)-2) := by
    have : (3:ℝ) ≤ t.prime := by exact_mod_cast hp
    have hu := flowU_range.1
    have hp : 0 ≤ (t.prime:ℝ)-2 := by linarith
    exact add_nonneg zero_le_one (mul_nonneg hu.le hp)
  have hb := mul_le_mul_of_nonneg_left hE ha
  have he := ceilNat_le_real (priceScale*prec*(flowDen+flowNum*(t.prime-2))) (flowDen*lower t.shift k)
    (Nat.mul_pos (by norm_num [flowDen]) hlow)
  have hp' : 2 ≤ t.prime := by omega
  push_cast [Nat.cast_sub hp'] at he
  apply hb.trans
  apply (le_div_iff₀ priceScale_real_pos).2
  unfold Tick.beta flowU
  exact (show (1+(flowNum:ℝ)/flowDen*((t.prime:ℝ)-2))*(prec/(lower t.shift k:ℝ))*priceScale =
    priceScale*prec*(flowDen+flowNum*((t.prime:ℝ)-2))/(flowDen*lower t.shift k) by
      unfold flowDen
      ring).le.trans he

theorem source_price_major (c : Config) {n gate i : ℕ} (hk : 0 < c.k)
    (hi : i ≤ c.H) (hf : c.fastValid)
    (hbr : 0 ≤ c.realCenter+(50/193:ℝ)*((c.H:ℝ)/c.k-(i:ℝ)/c.k+(gate:ℝ)/(2*c.k))) :
    (1000002/1000000:ℝ)*6*exp (-(i:ℝ)/c.k)*2^n*
        (c.realCenter+(50/193:ℝ)*((c.H:ℝ)/c.k-(i:ℝ)/c.k+(gate:ℝ)/(2*c.k))) ≤
      ((c.sourcePrice n gate i).c1:ℝ)/priceScale := by
  let q := 50000*(2*max c.cutoff (c.H-i)+gate)
  let w := 193*c.centerMilli*2*c.k
  let top := if c.marked then q-w else q+w
  have hk' : (0:ℝ)<c.k := by exact_mod_cast hk
  have hp : c.realCenter+(50/193:ℝ)*((c.H:ℝ)/c.k-(i:ℝ)/c.k+(gate:ℝ)/(2*c.k)) ≤
      (top:ℝ)/(193000*2*c.k) := by
    have hmax : (c.H:ℝ)-i ≤ ((max c.cutoff (c.H-i):ℕ):ℝ) := by
      rw [← Nat.cast_sub hi]
      exact_mod_cast le_max_right c.cutoff (c.H-i)
    unfold Config.realCenter top
    have hq : ((q:ℕ):ℝ) = 50000*(2*(max c.cutoff (c.H-i):ℕ)+gate) := by dsimp [q,w]; push_cast <;> ring
    have hw : ((w:ℕ):ℝ) = 193*c.centerMilli*2*c.k := by dsimp [q,w]; push_cast <;> ring
    have hden : 0 < (193000:ℝ)*2*c.k := by positivity
    split_ifs
    · apply (le_div_iff₀ hden).2
      have hsub : (q:ℝ)-(w:ℝ) ≤ ((q-w:ℕ):ℝ) := by
        by_cases hwq : w ≤ q
        · rw [Nat.cast_sub hwq]
        · have hc : (q:ℝ) ≤ w := by exact_mod_cast (by omega : q ≤ w)
          linarith [Nat.cast_nonneg (α:=ℝ) (q-w)]
      have h := mul_le_mul_of_nonneg_right hmax (show 0 ≤ (100000:ℝ) by norm_num)
      field_simp
      nlinarith only [h,hsub,hq,hw]
    · apply (le_div_iff₀ hden).2
      push_cast
      rw [hq,hw]
      have h := mul_le_mul_of_nonneg_right hmax (show 0 ≤ (100000:ℝ) by norm_num)
      field_simp
      nlinarith only [h]
  have he := ceilNat_le_real (c.sourceNumerator n gate i) (100000*193000*2*c.k*expUnit)
    (Nat.mul_pos (Nat.mul_pos (by decide) hk) (by norm_num [expUnit]))
  have h1 := mul_le_mul (hf i hi) hp hbr (by positivity : 0 ≤ (lane c.fast i:ℝ)/expUnit)
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (100001/100000:ℝ)*6*2^n by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (show (1000002/1000000:ℝ) ≤ 100001/100000 by norm_num)
    (show 0 ≤ 6*exp (-(i:ℝ)/c.k)*2^n*
      (c.realCenter+(50/193:ℝ)*((c.H:ℝ)/c.k-(i:ℝ)/c.k+(gate:ℝ)/(2*c.k))) by positivity)
  apply (le_div_iff₀ priceScale_real_pos).2
  have h4 : (100001/100000:ℝ)*6*2^n*((lane c.fast i:ℝ)/expUnit)*
        ((top:ℝ)/(193000*2*c.k))*priceScale ≤
      ((c.sourcePrice n gate i).c1:ℝ) := by
    unfold Config.sourcePrice
    dsimp only
    have ht : (c.sourceNumerator n gate i:ℝ) = 100001*6*priceScale*(2:ℝ)^n*top*lane c.fast i := by
      unfold Config.sourceNumerator top q w
      split <;> push_cast <;> ring
    rw [ht] at he
    push_cast at he
    calc
      _ = 100001*6*priceScale*(2:ℝ)^n*top*lane c.fast i/(100000*193000*2*c.k*expUnit) := by ring
      _ ≤ _ := by norm_num at he ⊢; exact he
  have h5 := mul_le_mul_of_nonneg_right h2 priceScale_real_pos.le
  have h6 := mul_le_mul_of_nonneg_right h3 priceScale_real_pos.le
  nlinarith only [h4,h5,h6]

end Second.Early


