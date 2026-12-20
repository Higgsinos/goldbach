import Second.Early.Safe02
import Second.Early.Packed

/-! The three actual prefix coordinates supply exact logarithmic costs
and directed rounded source costs. Every singleton preserves the
initial external totient ratio. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Flow
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def prefixLog02 (logs : Array ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun a i => a+logs[i]?.getD 0) 0

structure PrefixSystem02 (r : ι → ℝ) (logs : Array ℕ) where
  coord : ℕ → ι
  set : ℕ → Finset ι
  zero : set 0=∅
  card : ∀ n ≤ 3,(set n).card=n
  insert : ∀ n<3,set (n+1)=insert (coord n) (set n)
  fresh : ∀ n<3,coord n∉set n
  prime : ∀ n<3,3 ≤ odds02[n]?.getD 0
  value : ∀ n<3,r (coord n)=((odds02[n]?.getD 0:ℕ):ℝ)-2
  logCoord : ∀ n<3,log ((odds02[n]?.getD 0:ℕ):ℝ) ≤ ((logs[n]?.getD 0:ℕ):ℝ)/logUnit02
  product_pos : ∀ n ≤ 3,0<prefixes02[n]?.getD 0
  cost_eq : ∀ n ≤ 3,cost r (set n)=log (prefixes02[n]?.getD 0:ℕ)
  cost_le : ∀ n ≤ 3,cost r (set n) ≤ (prefixLog02 logs n:ℝ)/logUnit02

theorem relative_gate02 {R Q d P : ℕ} (hR : 0<R) (hQ : 0<Q) (hd : 0<d) (hP : 0<P)
    (hgate : d*Q*P ≤ R) : log (P:ℝ) ≤ rootX02 R Q d := by
  have hn : (0:ℝ) < R := by exact_mod_cast hR
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hcast : (d:ℝ)*Q*P ≤ R := by exact_mod_cast hgate
  have h := log_le_log (by positivity : (0:ℝ)<(d:ℝ)*Q*P) hcast
  rw [log_mul (by positivity : (d:ℝ)*Q≠0) hp.ne',log_mul hd'.ne' hq.ne'] at h
  unfold rootX02
  linarith

theorem shortBeta02_bound (p : ℕ) (hp : 3 ≤ p) :
    (1+flowU*((p:ℝ)-2))/(p:ℝ) ≤ (ceilNat (priceScale*(flowDen+flowNum*(p-2))) (flowDen*p):ℝ)/priceScale := by
  have hden : 0<flowDen*p := Nat.mul_pos (by decide) (by omega)
  have h := ceilNat_le_real (priceScale*(flowDen+flowNum*(p-2))) _ hden
  have hp' : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  push_cast [Nat.cast_sub (show 2 ≤ p by omega)] at h
  apply (le_div_iff₀ priceScale_real_pos).mpr
  convert h using 1 <;> unfold flowU <;> norm_num [flowNum,flowDen] <;> field_simp [hp'.ne'] <;> ring

theorem shortBeta02_le_one (p : ℕ) (hp : 3 ≤ p) :
    ceilNat (priceScale*(flowDen+flowNum*(p-2))) (flowDen*p) ≤ priceScale := by
  apply Pack.ceil_le (Nat.mul_pos (by decide) (by omega))
  apply Nat.mul_le_mul_left
  norm_num [flowDen,flowNum]
  omega

theorem safe02_relative (r : ι → ℝ) (hr : ∀ p,0<r p) (logs : Array ℕ) (P : PrefixSystem02 r logs)
    (symbol : Bool) (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (R Q φ qlog : ℕ) (hR : 0<R) (hQ : 0<Q) (hφ : 0<φ)
    (hqlog : log (Q:ℝ) ≤ (qlog:ℝ)/logUnit02)
    (hQR : Q ≤ R) (b : Bool) :
    RelativeValid r (rootH02 R) (center02 Q) (rootX02 R Q 1) ((φ:ℝ)/Q)
      (compactC r symbol) (maskAmplitude (P.set 3)) b (safe02Piece logs R Q φ qlog 3 1 0 b) := by
  let V := fun (n d dl : ℕ) b a => n ≤ 3 → 0<d → log (d:ℝ) ≤ (dl:ℝ)/logUnit02 → 
    RelativeValid r (rootH02 R) (center02 Q) (rootX02 R Q d) ((φ:ℝ)/Q)
      (compactC r symbol) (maskAmplitude (P.set n)) b a
  have hchoose (n d dl : ℕ) (b : Bool) (a a' : AffineNat) (h : V n d dl b a) (h' : V n d dl b a') : V n d dl b (a.choose a') := by
    intro hn hd hl
    exact relative_choose (h hn hd hl) (h' hn hd hl)
  have hcap (n d dl : ℕ) : V n d dl true Config.cap := by
    intro _ _ _
    exact relative_cap r hr symbol hv hc _ _ _ _ _ (by intro p; unfold maskAmplitude; split <;> norm_num)
  have hzero (d dl : ℕ) (b : Bool) (hdQ : d*Q ≤ R) : V 0 d dl b (source02 R Q φ qlog d dl 0 0) := by
    intro hn hd hl
    have hg := relative_gate02 hR hQ hd (P.product_pos 0 (by decide)) (by simpa [prefixes02] using hdQ)
    rw [←P.cost_eq 0 (by decide)] at hg
    have hpre : cost r (P.set 0) ≤ (0:ℝ)/logUnit02 := by rw [P.zero]; simp [cost]
    have h := source02_relative r hr symbol hv hc (P.set 0) R Q φ d qlog dl 0 hR hQ hφ hd hg hqlog hl hpre b
    rwa [P.card 0 (by decide)] at h
  have hsource (n d dl : ℕ) (b : Bool) (hgate : d*Q*(prefixes02[n+1]?.getD 0) ≤ R) :
      V (n+1) d dl b (source02 R Q φ qlog d dl (n+1) (prefixLog02 logs (n+1))) := by
    intro hn hd hl
    have hg := relative_gate02 hR hQ hd (P.product_pos (n+1) hn) hgate
    rw [←P.cost_eq (n+1) hn] at hg
    have h := source02_relative r hr symbol hv hc (P.set (n+1)) R Q φ d qlog dl (prefixLog02 logs (n+1))
      hR hQ hφ hd hg hqlog hl (P.cost_le (n+1) hn) b
    rwa [P.card (n+1) hn] at h
  have hmove (n d dl : ℕ) (b : Bool) (a a' : AffineNat) (h : V n d dl b a)
      (h' : V n (d*(odds02[n]?.getD 0)) (dl+logs[n]?.getD 0) (!b) a') :
      V (n+1) d dl b (a.move (a')
        (ceilNat (priceScale*flowDen) (flowNum*((odds02[n]?.getD 0)-2)))
        (ceilNat (priceScale*(flowDen+flowNum*((odds02[n]?.getD 0)-2))) (flowDen*(odds02[n]?.getD 0)))) := by
    intro hn hd hl
    have hn' : n<3 := by omega
    let p := odds02[n]?.getD 0
    let l := logs[n]?.getD 0
    have hpr : 3 ≤ p := P.prime n hn'
    have hp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    have hval : r (P.coord n)=(p:ℝ)-2 := by
      have h := P.value n hn'
      exact h
    have hlog : log (p:ℝ) ≤ (l:ℝ)/logUnit02 := P.logCoord n hn'
    have hdl : log ((d*p:ℕ):ℝ) ≤ ((dl+l:ℕ):ℝ)/logUnit02 := by
      rw [Nat.cast_mul,log_mul hd'.ne' hp.ne']
      push_cast
      rw [add_div]
      linarith
    have hx := h (by omega) hd hl
    have hy := h' (by omega) (Nat.mul_pos hd (by omega)) hdl
    have heq : rootX02 R Q (d*p)=rootX02 R Q d-log (p:ℝ) := by
      unfold rootX02
      rw [Nat.cast_mul,log_mul hd'.ne' hp.ne']
      ring
    rw [heq] at hy
    have hβ : (0:ℝ)<φ/Q := div_pos (by exact_mod_cast hφ) (by exact_mod_cast hQ)
    have ha : ∀ q,0 ≤ maskAmplitude (P.set n) q := by intro q; unfold maskAmplitude; split <;> norm_num
    have hα : 1*((r (P.coord n))⁻¹/flowU) ≤ (ceilNat (priceScale*flowDen) (flowNum*(p-2)):ℝ)/priceScale := by
      rw [hval,one_mul]
      exact tick_alpha_bound (t:=⟨p,0,0⟩) hpr
    have hshift : log (r (P.coord n)+2) ≤ log (p:ℝ) := by rw [hval,sub_add_cancel]
    have hb : attenuation r (P.coord n) flowU (log (p:ℝ)) ≤ (ceilNat (priceScale*(flowDen+flowNum*(p-2))) (flowDen*p):ℝ)/priceScale := by
      unfold attenuation
      rw [hval,exp_neg,exp_log hp,←div_eq_mul_inv]
      exact shortBeta02_bound p hpr
    have h := relative_move r _ _ _ _ _ _ (P.coord n) b a a' _ _
      (hr _) flowU_range.1 flowU_range.2 hβ ha (δ:=1) (by norm_num) hshift hα hb (shortBeta02_le_one p hpr) hx hy
    rw [mask_insert_update _ _ (P.fresh n hn'),←P.insert n hn'] at h
    exact h
  have rules : Safe02Rules logs R Q φ qlog V := ⟨hchoose,hcap,hzero,hsource,hmove⟩
  have h := rules.sound 3 1 0 b (by simpa using hQR)
  exact h (by decide) (by decide) (by simp [logUnit02])

end Second.Early

