import Second.Early.Compare02
import Second.Early.ProfileSound

/-! In a three-coordinate cell the initial external totient ratio
remains inside the primitive budget. The varying part of the budget is
transferred by the same strictly positive singleton channel. -/
noncomputable section
set_option maxRecDepth 32768
namespace Second.Early
open Finset Real Second.Flow
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def RelativeValid (r : ι→ℝ) (H c x β₀ : ℝ) (C : Finset ι→ℝ)
    (a : ι→ℝ) (b : Bool) (P : AffineNat) : Prop :=
  ∀ γ : ℝ,0 < γ → γ ≤ 1 → SupportBound r H (50/193) c 10000000 x (β₀*γ) (signValue b) C a (P.eval γ)

theorem relative_choose {r : ι→ℝ} {H c x β₀ : ℝ} {C : Finset ι→ℝ} {a : ι→ℝ}
    {b : Bool} {P Q : AffineNat}
    (hP : RelativeValid r H c x β₀ C a b P) (hQ : RelativeValid r H c x β₀ C a b Q) :
    RelativeValid r H c x β₀ C a b (P.choose Q) :=
  AffineNat.choose_valid P Q hP hQ

theorem relative_cap (r : ι→ℝ) (hr : ∀ p,0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (H c x β₀ : ℝ) (a : ι→ℝ) (ha : ∀ p,a p ≤ 1) :
    RelativeValid r H c x β₀ (compactC r symbol) a true Config.cap := by
  intro γ hγ hγ'
  have h := cap_valid r hr symbol hv hc H c x (β₀*γ) a ha
  simpa [signValue,Config.cap,AffineNat.eval] using h

theorem relative_move (r : ι→ℝ) (H c x β₀ : ℝ) (C : Finset ι→ℝ)
    (a : ι→ℝ) (p : ι) (b : Bool) (P Q : AffineNat) (m1 b1 : ℕ)
    {u d δ : ℝ} (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1)
    (hβ₀ : 0 < β₀) (ha : ∀ q,0 ≤ a q) (hδ : 0 ≤ δ)
    (hshift : log (r p+2) ≤ d) (hα : δ*((r p)⁻¹/u) ≤ m1/(priceScale:ℝ))
    (hatt : attenuation r p u d ≤ b1/(priceScale:ℝ)) (hb : b1 ≤ priceScale)
    (hP : RelativeValid r H c x β₀ C a b P)
    (hQ : RelativeValid r H c (x-d) β₀ C a (!b) Q) :
    RelativeValid r H c x β₀ C (Function.update a p (a p+δ)) b (P.move Q m1 b1) := by
  intro γ hγ hγ'
  have hbpos := (attenuation_pos r p hr hu.le (d:=d)).trans_le hatt
  have hble : (b1:ℝ)/priceScale ≤ 1 := (div_le_one priceScale_real_pos).mpr (by exact_mod_cast hb)
  have hγb := mul_pos hγ hbpos
  have hγb' := mul_le_one₀ hγ' hbpos.le hble
  have hβ := mul_pos hβ₀ hγ
  have hatt' : (β₀*γ)*attenuation r p u d ≤ β₀*(γ*(b1/(priceScale:ℝ))) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hatt hβ.le
  have ho := hQ _ hγb hγb'
  have hbase : SupportBound r H (50/193) c 10000000 (x-d)
      ((β₀*γ)*attenuation r p u d) (-signValue b) C a (Q.eval (γ*(b1/(priceScale:ℝ)))) := by
    rw [← signValue_flip]
    intro T hT R lam hlam
    exact ho T (feasible_mono_beta _ _ _ _ _ _ _ _ T hT
      (mul_pos hβ (attenuation_pos r p hr hu.le)) hatt') R lam hlam
  have h := support_singleton r H (50/193) c 10000000 x (β₀*γ) (signValue b) C a p
    (A:=P.eval γ) (B:=0) (A':=Q.eval (γ*(b1/(priceScale:ℝ)))) (B':=0)
    (α:=m1/(priceScale:ℝ)) hr hu hu' (by norm_num) hβ ha hδ hshift
    (P.eval_nonneg hγ.le) (by norm_num) (Q.eval_nonneg hγb.le) (by norm_num) hα
    (by simpa using hP γ hγ hγ') (by simpa using hbase)
  intro T hT R lam hlam
  have h' := h T hT R lam hlam
  have hm := AffineNat.move_eval P Q m1 b1 hγ.le
  linarith only [h',hm]

def rootH02 (R : ℕ) : ℝ := 2*log R
def rootX02 (R Q d : ℕ) : ℝ := log R-log Q-log d
def center02 (Q : ℕ) : ℝ := if Q=1 then 0.558 else -0.205

theorem source02_relative (r : ι→ℝ) (hr : ∀ p,0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hc : (Fintype.card ι:ℝ) ≤ exp 460)
    (I : Finset ι) (R Q φ d qlog dlog prefixLog : ℕ)
    (hR : 0 < R) (hQ : 0 < Q) (hφ : 0 < φ) (hd : 0 < d)
    (hgate : cost r I ≤ rootX02 R Q d)
    (hqlog : log Q ≤ (qlog:ℝ)/logUnit02) (hdlog : log d ≤ (dlog:ℝ)/logUnit02)
    (hpre : cost r I ≤ (prefixLog:ℝ)/logUnit02) (b : Bool) :
    RelativeValid r (rootH02 R) (center02 Q) (rootX02 R Q d) ((φ:ℝ)/Q)
      (compactC r symbol) (maskAmplitude I) b (source02 R Q φ qlog d dlog I.card prefixLog) := by
  have hRn : (0:ℝ) < R := by exact_mod_cast hR
  have hQn : (0:ℝ) < Q := by exact_mod_cast hQ
  have hφn : (0:ℝ) < φ := by exact_mod_cast hφ
  have hdn : (0:ℝ) < d := by exact_mod_cast hd
  have hβ : (0:ℝ) < φ/Q := div_pos hφn hQn
  let v := 50000*(2*(qlog+dlog)+prefixLog)
  let f := if Q=1 then v+193*558*logUnit02*2 else v-193*205*logUnit02*2
  let br := center02 Q+(50/193:ℝ)*(log Q+log d+cost r I/2)
  have hbr : br ≤ (f:ℝ)/(193000*logUnit02*2) := by
    have hpre' : cost r I/2 ≤ (prefixLog:ℝ)/(2*logUnit02) := by
      calc
        _ ≤ ((prefixLog:ℝ)/logUnit02)/2 := div_le_div_of_nonneg_right hpre (by norm_num)
        _ = _ := by ring
    have hbr' : br ≤ center02 Q+(50/193:ℝ)*((qlog:ℝ)/logUnit02+dlog/logUnit02+
        (prefixLog:ℝ)/(2*logUnit02)) := by unfold br; linarith only [hqlog,hdlog,hpre']
    refine hbr'.trans ?_
    have hv' : (v:ℝ)=50000*(2*((qlog:ℝ)+dlog)+prefixLog) := by dsimp [v]; push_cast; ring
    unfold f center02
    split
    · push_cast
      rw [hv']
      norm_num [logUnit02]
      ring_nf
      linarith
    · have hh : (v:ℝ)-(193*205*logUnit02*2:ℕ) ≤ ((v-193*205*logUnit02*2:ℕ):ℝ) := by
        by_cases ht : 193*205*logUnit02*2 ≤ v
        · rw [Nat.cast_sub ht]
        · have ht' : (v:ℝ) ≤ (193*205*logUnit02*2:ℕ) := by exact_mod_cast (le_of_lt (lt_of_not_ge ht))
          linarith [Nat.cast_nonneg (α:=ℝ) (v-193*205*logUnit02*2)]
      rw [hv'] at hh
      have hL : (0:ℝ) < logUnit02 := by norm_num [logUnit02]
      have hw : ((193*205*logUnit02*2:ℕ):ℝ)=193*205*(logUnit02:ℝ)*2 := by push_cast; ring
      rw [hw] at hh
      apply (le_div_iff₀ (show 0 < (193000:ℝ)*logUnit02*2 by positivity)).mpr
      have he : (-0.205+(50/193:ℝ)*((qlog:ℝ)/logUnit02+dlog/logUnit02+
           (prefixLog:ℝ)/(2*logUnit02)))*(193000*logUnit02*2) =
           50000*(2*((qlog:ℝ)+dlog)+prefixLog)-193*205*(logUnit02:ℝ)*2 := by
        field_simp [hL.ne'] <;> ring
      rw [he]
      exact hh
  have hcoeff : (1000002/1000000:ℝ)*6*((φ:ℝ)*d/R)*2^I.card*br ≤ ((source02 R Q φ qlog d dlog I.card prefixLog).c1:ℝ)/priceScale := by
    have hh := mul_le_mul_of_nonneg_left hbr (show 0 ≤ (1000002/1000000:ℝ)*6*((φ:ℝ)*d/R)*2^I.card by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show (1000002/1000000:ℝ) ≤ 100001/100000 by norm_num)
      (show 0 ≤ 6*((φ:ℝ)*d/R)*2^I.card*((f:ℝ)/(193000*logUnit02*2)) by positivity)
    have hd' : 0 < 100000*R*193000*logUnit02*2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hR) (by decide)) (by decide)) (by decide)
    have h := ceilNat_le_real (priceScale*100001*6*φ*d*2^I.card*f) _ hd'
    push_cast at h
    calc
      _ ≤ _ := hh
      _ = (1000002/1000000:ℝ)*(6*((φ:ℝ)*d/R)*2^I.card*((f:ℝ)/(193000*logUnit02*2))) := by ring
      _ ≤ _ := h₂
      _ ≤ _ := by
        unfold source02
        dsimp only
        apply (le_div_iff₀ priceScale_real_pos).mpr
        convert h using 1 <;> norm_num [logUnit02] <;> field_simp [hRn.ne'] <;> ring
  have hExp : exp (-rootX02 R Q d)=((Q:ℝ)*d)/R := by
    rw [show -rootX02 R Q d=log Q+log d-log R by unfold rootX02; ring,
      exp_sub,exp_add,exp_log hQn,exp_log hdn,exp_log hRn]
  intro γ hγ hγ'
  have h := compact_short_price r hr symbol hv hc (rootH02 R) (50/193) (center02 Q)
    (rootX02 R Q d) ((φ:ℝ)/Q*γ) I (mul_pos hβ hγ) hgate (signValue b) (by rw [signValue_abs])
  have hmul := mul_le_mul_of_nonneg_left hcoeff hγ.le
  have hbrEq : center02 Q+50/193*(rootH02 R/2-rootX02 R Q d+cost r I/2)=br := by
    unfold rootH02 rootX02 br
    ring
  rw [hExp,hbrEq] at h
  intro T hT A lam hlam
  have hh := h T hT A lam hlam
  have hfactor : ((φ:ℝ)/Q*γ)*(1000002/1000000)*6*((Q:ℝ)*d/R)*2^I.card*br =
      γ*((1000002/1000000)*6*((φ:ℝ)*d/R)*2^I.card*br) := by field_simp [hQn.ne'] <;> ring
  rw [hfactor] at hh
  unfold AffineNat.eval source02
  simp only [Nat.cast_zero,zero_div,zero_add]
  exact hh.trans hmul

end Second.Early

