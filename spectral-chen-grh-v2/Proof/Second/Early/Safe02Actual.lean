import Second.Early.Safe02Support
import Second.Early.ActualPrice
import Second.Early.LowSets

/-! The three-coordinate system is the full low-prime set with cutoff
seven. It supplies the exact normalization and the actual primitive
character density for each admissible prime power. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Flow Second.Rows Second.Rows.ActualDensity
open SignedReflection.Targets
open scoped Classical
open SpectralChen.Resolvent.Finite (prec lower log_bound)

set_option maxRecDepth 32768

def Z02 : ℝ := log 7

theorem low02_set : lowPrimes Z02=({3,5,7}:Finset ℕ) := by
  have h : exp Z02=7 := by unfold Z02; exact exp_log (by norm_num)
  rw [show lowPrimes Z02=(range 8).filter (fun p => p.Prime ∧ 3 ≤ p) from lowPrimes_between
    (a:=7) (b:=8) (by rw [h]; norm_num) (by rw [h]; norm_num) (by intro p hp hq; omega)]
  decide +kernel

def p3 : I Z02 := ⟨3,by rw [low02_set]; decide⟩
def p5 : I Z02 := ⟨5,by rw [low02_set]; decide⟩
def p7 : I Z02 := ⟨7,by rw [low02_set]; decide⟩

def coord02 (n : ℕ) : I Z02 := if n=0 then p3 else if n=1 then p5 else p7

def set02 (n : ℕ) : Finset (I Z02) := if n=0 then ∅ else if n=1 then {p3} else if n=2 then {p3,p5} else {p3,p5,p7}

theorem set02_full : set02 3=univ := by
  ext p
  constructor
  · intro _; exact mem_univ _
  · intro _
    have he : ∀ q : ℕ, q∈lowPrimes Z02 ↔ q∈({3,5,7}:Finset ℕ) := by intro q; rw [low02_set]
    have hp := (he p.val).mp p.property
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h
    · have h' : p=p3 := Subtype.ext h; rw [h']; simp [set02]
    · have h' : p=p5 := Subtype.ext h; rw [h']; simp [set02]
    · have h' : p=p7 := Subtype.ext h; rw [h']; simp [set02]

theorem cost_coord02 (p : I Z02) : log (r Z02 p+2)=log (p.val:ℝ) := by unfold r; rw [sub_add_cancel]

theorem prefix02_cost_eq (n : ℕ) (hn : n ≤ 3) : cost (r Z02) (set02 n)=log ((prefixes02[n]?.getD 0:ℕ):ℝ) := by
  interval_cases n
  · change cost (r Z02) ∅=log 1
    simp [cost]
  · change cost (r Z02) {p3}=log 3
    rw [cost,sum_singleton,cost_coord02]
    rfl
  · have h : p3∉({p5}:Finset (I Z02)) := by decide
    change cost (r Z02) ({p3,p5}:Finset (I Z02))=log 15
    rw [cost_insert _ h,cost,sum_singleton,cost_coord02,cost_coord02]
    change log (3:ℝ)+log 5=log 15
    rw [←log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]
    norm_num
  · have h : p3∉({p5,p7}:Finset (I Z02)) := by decide
    have h' : p5∉({p7}:Finset (I Z02)) := by decide
    change cost (r Z02) ({p3,p5,p7}:Finset (I Z02))=log 105
    rw [cost_insert _ h,cost_insert _ h',cost,cost_coord02,cost_coord02,sum_singleton,cost_coord02]
    change log (3:ℝ)+(log 5+log 7)=log 105
    rw [←log_mul (by norm_num : (5:ℝ)≠0) (by norm_num : (7:ℝ)≠0),←log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (5:ℝ)*7≠0)]
    norm_num
def prefix02 : PrefixSystem02 (r Z02) logs02 where
  coord := coord02
  set := set02
  zero := by simp [set02]
  card := by
    intro n hn
    interval_cases n <;> decide +kernel
  insert := by
    intro n hn
    interval_cases n <;> decide +kernel
  fresh := by
    intro n hn
    interval_cases n <;> decide +kernel
  prime := by
    intro n hn
    interval_cases n <;> decide
  value := by
    intro n hn
    interval_cases n <;> norm_num [coord02,odds02,p3,p5,p7,r]
  logCoord := by
    intro n hn
    interval_cases n
    · exact (by
        have h := log_bound (x:=3) (a:=1098612288669) (b:=10^12) (by decide) (by decide) (by decide +kernel)
        exact h)
    · exact (by
        have h := log_bound (x:=5) (a:=1609437912435) (b:=10^12) (by decide) (by decide) (by decide +kernel)
        exact h)
    · exact (by
        have h := log_bound (x:=7) (a:=1945910149056) (b:=10^12) (by decide) (by decide) (by decide +kernel)
        exact h)
  product_pos := by
    intro n hn
    interval_cases n <;> decide
  cost_eq := prefix02_cost_eq
  cost_le := by
    intro n hn
    rw [prefix02_cost_eq n hn]
    exact log_bound (by interval_cases n <;> decide) (by decide) (by interval_cases n <;> decide +kernel)

theorem vacant02 : vacant (r Z02) ∅ = (5/16:ℝ) := by
  rw [vacant_lowPrimes,low02_set]
  norm_num [Finset.prod_insert]

theorem card02 : (Fintype.card (I Z02):ℝ) ≤ exp 460 := by
  have h : Fintype.card (I Z02)=3 := by simp [I,low02_set]
  rw [h]
  norm_num
  exact (by norm_num : (3:ℝ)≤460+1).trans (add_one_le_exp 460)

theorem root02_height {N : ℕ} {row : Row02} (hr : row ∈ rows02)
    (hl : (row.left:ℝ)/16 ≤ log N) : 0<row.root ∧ log (row.root:ℝ) ≤ log N/2 := by
  have h : rows02.all (fun row => decide (0<row.root ∧ row.root*prec ≤ lower row.left 32))=true := by decide +kernel
  obtain ⟨hp,hh⟩ := of_decide_eq_true ((List.all_eq_true.mp h) row hr)
  have h' := log_bound hp (by decide : 0<32) hh
  exact ⟨hp,by linarith⟩

theorem actual02_support (G : GRH) {N Q : ℕ} {row : Row02} (hr : row ∈ rows02) (hN : 0 < N)
    (hL : 14 ≤ log N) (hL' : log N ≤ 21) (hl : (row.left:ℝ)/16 ≤ log N)
    (hQ : 0<Q) (hQR : Q ≤ row.root) (qlog : ℕ) (hlog : log (Q:ℝ) ≤ (qlog:ℝ)/logUnit02)
    (hbig : ∀ p ∈ Q.primeFactors,Z02 < log p) (hcN : N.Coprime Q)
    (hm : Q=1 ∨ (11 ≤ Q ∧ 10 ≤ Q.totient ∧ ∀ n ∈ SpectralChen.Intervals.Rows.Quadratic.Mark.Early.tiny,n.Coprime Q))
    (symbol b : Bool) :
    (signValue b)*centered (r Z02) (actual N Z02 Q)
      (observable (r Z02) (compactC (r Z02) symbol) ∅ (fun _=>1)) ≤ (safe02Price logs02 row.root Q Q.totient qlog b:ℝ)/priceScale := by
  have hNpos : (16:ℝ) ≤ N := by
    by_contra! h
    have hlt : N <16 := by exact_mod_cast h
    have h'' : N ≤ 15 := by omega
    have hn : (N:ℝ) ≤ 15 := by exact_mod_cast h''
    have hN' : log (N:ℝ) ≤ log 15 := log_le_log (by exact_mod_cast hN) hn
    have h15 := SpectralChen.Resolvent.Finite.log_bound (x:=15) (a:=3) (b:=1) (by decide) (by decide) (by decide +kernel)
    norm_num at h15
    linarith
  obtain ⟨hR,hheight⟩ := root02_height hr hl
  have hv : (1/1000:ℝ) ≤ vacant (r Z02) ∅ := by rw [vacant02]; norm_num
  have hφ := Nat.totient_pos.mpr hQ
  have hβ : (0:ℝ)<Q.totient/Q := div_pos (by exact_mod_cast hφ) (by exact_mod_cast hQ)
  have hBox := very_short_box G hNpos hL hL' (Q:=Q) (Z:=Z02) (H:=rootH02 row.root) (x:=rootX02 row.root Q 1)
    (β:= (Q.totient:ℝ)/Q) hQ (by unfold Z02; rw [exp_log (by norm_num : (0:ℝ)<7)]; norm_num)
    (by unfold rootH02 rootX02; rw [Nat.cast_one,log_one]; linarith)
    (by unfold rootX02; rw [Nat.cast_one,log_one]; linarith)
    (hv.trans (active_ge_vacant N Z02)) le_rfl hbig hcN hm
  have h := safe02_relative (r Z02) (r_pos Z02) logs02 prefix02 symbol hv card02 row.root Q Q.totient qlog hR hQ hφ hlog hQR b
  have h' := h 1 (by norm_num) le_rfl
  change SupportBound (r Z02) (rootH02 row.root) (50/193) (center02 Q) 10000000 (rootX02 row.root Q 1)
    (((Q.totient:ℝ)/Q)*1) (signValue b) (compactC (r Z02) symbol) (maskAmplitude (set02 3))
    ((safe02Piece logs02 row.root Q Q.totient qlog 3 1 0 b).eval 1) at h'
  have heq : maskAmplitude (set02 3)=(fun _=> (1:ℝ)) := by rw [set02_full]; funext p; simp [maskAmplitude]
  rw [heq,mul_one] at h'
  have hbox : Feasible (r Z02) (rootH02 row.root) (50/193) (center02 Q) 10000000 (rootX02 row.root Q 1)
      ((Q.totient:ℝ)/Q) (actual N Z02 Q) := hBox
  have hp := h' (actual N Z02 Q) hbox ∅ (fun _=>1) (fun p => ⟨by norm_num,le_rfl⟩)
  unfold safe02Price AffineNat.total
  unfold AffineNat.eval at hp
  simp only [one_mul] at hp
  push_cast
  rw [add_div]
  exact hp

end Second.Early


