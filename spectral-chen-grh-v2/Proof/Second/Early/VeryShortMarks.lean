import Second.Early.VeryShortGeometry
import Second.Early.PrimePower

/-! Genuine principal and prime-power readings in the full
three-coordinate system. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open scoped Classical
open SpectralChen.Resolvent.Finite (prec lower log_bound)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

theorem primes02_match : primes02.map Prod.fst=SpectralChen.Resolvent.Finite.Early.basis := by decide +kernel

theorem primes02_complete {q : ℕ} (hq : q.Prime) (hlo : 11 ≤ q) (hhi : q ≤ 1500) : ∃ l,(q,l)∈primes02 := by
  have hh := SpectralChen.Resolvent.Finite.Early.listed_prime hq hlo hhi
  rw [←primes02_match] at hh
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hh
  rcases a with ⟨p,l⟩
  change p=q at he
  subst p
  exact ⟨l,ha⟩

theorem primes02_log {q l : ℕ} (h : (q,l)∈primes02) : log (q:ℝ) ≤ (l:ℝ)/logUnit02 := by
  have hh : primes02.all (fun p => decide (0<p.1 ∧ p.1*prec ≤ lower p.2 logUnit02))=true := by decide +kernel
  obtain ⟨hp,ht⟩ := of_decide_eq_true ((List.all_eq_true.mp hh) (q,l) h)
  exact log_bound hp (by decide) ht

theorem very_short_logs {N : ℕ} {row : Row02} (hr : row∈rows02)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16) : 14 ≤ log N ∧ log N ≤ 21 := by
  have h := geometry02_checked hr
  have h₁ : (224:ℝ) ≤ row.left := by exact_mod_cast h.1
  have h₂ : ((row.left+1:ℕ):ℝ) ≤ 336 := by exact_mod_cast (show row.left+1 ≤ 336 by have := h.2.1; omega)
  exact ⟨by linarith,by linarith⟩

theorem very_short_plain_lower (G : GRH) {N : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16) :
    let c := actualCell02 N row hr hN hu
    1-(16/1000000000000:ℝ)-(safe02Price logs02 row.root 1 1 0 true:ℝ)/priceScale ≤ c.starAverage c.FF := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  have h := very_short_logs hr hl hu
  have hR := (root02_height hr hl).1
  have hh := actual02_support G hr hN h.1 h.2 hl (Q:=1) (by decide) (by omega) 0 (by simp)
    (by simp) (by simp) (Or.inl rfl) false true
  have hv : (1/1000:ℝ) ≤ vacant (r Z02) ∅ := by rw [vacant02]; norm_num
  have ht := (compact_symbol_bounds (r Z02) (r_pos Z02) false hv card02).2.2.2.1
  have hreading := F_reading N Z02 1 he hN (h:=16384) (by norm_num) ht
    (D:=(safe02Price logs02 row.root 1 1 0 true:ℝ)/priceScale) (by simpa [signValue,compactC] using hh)
  rw [starProgression_one] at hreading
  simp only [Nat.totient_one,Nat.cast_one,one_mul] at hreading
  exact hreading

theorem very_short_mark_upper (G : GRH) {N q a l : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16)
    (hqa : q.Prime) (ha : 1 ≤ a) (hlarge : 11 ≤ q) (hqN : ¬q∣N) (hqR : q^a ≤ row.root)
    (htable : (q,l)∈primes02) :
    let c := actualCell02 N row hr hN hu
    c.starNormProgression c.VV (q^a) ≤ (1+(safe02Price logs02 row.root (q^a) (q^a).totient (a*l) false:ℝ)/priceScale+
        eh 16384*((3/2)*log N)/(vacant (r Z02) ∅))/(q^a).totient := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  let Q := q^a
  have hqpos : (0:ℝ)<q := by exact_mod_cast hqa.pos
  have hqZ : Z02<log q := by
    unfold Z02
    apply log_lt_log (by norm_num)
    exact_mod_cast (show 7<q by omega)
  obtain ⟨hQ,hbig,hcop,hcount⟩ := primePower_conditions hqa ha hqZ hqN
  have hm := mark02_conditions hqa ha hlarge
  have hlog : log (Q:ℝ) ≤ ((a*l:ℕ):ℝ)/logUnit02 := by
    have h := primes02_log htable
    rw [Nat.cast_pow,log_pow]
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h := very_short_logs hr hl hu
  have hh := actual02_support G hr hN h.1 h.2 hl hQ hqR (a*l) hlog hbig hcop (Or.inr hm) true false
  have hv : (1/1000:ℝ) ≤ vacant (r Z02) ∅ := by rw [vacant02]; norm_num
  have ht := (compact_symbol_bounds (r Z02) (r_pos Z02) true hv card02).2.2.2.2
  have hp := V_reading N Q Z02 he hN hQ (h:=16384) (by norm_num) ht
    (U:=(safe02Price logs02 row.root Q Q.totient (a*l) false:ℝ)/priceScale) (by simpa [signValue,compactC] using hh)
  have hφ : (0:ℝ)<Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  show c.starNormProgression c.VV Q ≤ _
  apply (le_div_iff₀ hφ).mpr
  change (starProgression N Z02 Q (fun t => lowV (16384*K (N-t) Z02))/normalizer N Z02)*(Q.totient:ℝ) ≤ _
  convert hp using 1 <;> unfold normalizer <;> ring

end Second.Early

