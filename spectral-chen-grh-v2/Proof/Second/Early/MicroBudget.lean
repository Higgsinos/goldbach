import Second.Early.MicroBook
import Second.Early.FortyBudget

/-! The direct square cap and shared restoration budget on the fine
logarithmic grid are derived from the actual low-prime product. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow SpectralChen.Lanes
open scoped Classical
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)

set_option maxRecDepth 32768

theorem prime_ratio_list (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps,3 ≤ p) :
    (∏ p ∈ ps.toFinset,((p:ℝ)-2)/((p:ℝ)-1)) =
      (((ps.map (fun p => p-2)).prod:ℕ):ℝ)/((ps.map (fun p => p-1)).prod:ℕ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := hp p (List.mem_cons_self ..)
    have hn' : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hn).1
    rw [List.toFinset_cons,Finset.prod_insert hn',ih hn.of_cons (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_sub (by omega : 2≤p),Nat.cast_sub (by omega : 1≤p),Nat.cast_ofNat,Nat.cast_one]
    exact div_mul_div_comm _ _ _ _

def squareCap03 (row : Row03) (ts : List Tick) : ℕ :=
  ceilNat (priceScale*row.hi*(ts.map (fun t => t.prime-1)).prod) (1600*(ts.map (fun t => t.prime-2)).prod)

theorem actual_U03 {N : ℕ} {g : Group03} {row : Row03} (hg : g ∈ groups03) (hr : row ∈ g.rows)
    (hu : log N < (row.hi:ℝ)/400) :
    (log N/4)/(vacant (r ((row.Z:ℝ)/16)) ∅) ≤ (squareCap03 row (ticks03.take g.count):ℝ)/priceScale := by
  let ts := ticks03.take g.count
  let ps := ts.map Tick.prime
  have hnd : ps.Nodup := ticks03_nodup hg
  have hp (p : ℕ) (h : p ∈ ps) : 3 ≤ p := by
    have h' : p ∈ lowPrimes ((row.Z:ℝ)/16) := by rw [actual_set03 hg hr]; exact List.mem_toFinset.mpr h
    exact (lowPrime_spec h').2.1
  let num := (ts.map (fun t => t.prime-2)).prod
  let den := (ts.map (fun t => t.prime-1)).prod
  have hnum : 0 < num := by
    unfold num
    apply List.prod_pos
    intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    have h := hp t.prime (List.mem_map.mpr ⟨t,ht,rfl⟩)
    omega
  have hden : 0 < den := by
    unfold den
    apply List.prod_pos
    intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    have h := hp t.prime (List.mem_map.mpr ⟨t,ht,rfl⟩)
    omega
  have hv : vacant (r ((row.Z:ℝ)/16)) ∅ = (num:ℝ)/den := by
    rw [vacant_lowPrimes,actual_set03 hg hr,prime_ratio_list ps hnd hp]
    simp only [ps,num,den,List.map_map]
    rfl
  have hnum' : (0:ℝ)<num := by exact_mod_cast hnum
  have hden' : (0:ℝ)<den := by exact_mod_cast hden
  have hd : 0 < 1600*num := by omega
  have hceil := ceilNat_le_real (priceScale*row.hi*den) (1600*num) hd
  change (log N/4)/(vacant (r ((row.Z:ℝ)/16)) ∅) ≤ (ceilNat (priceScale*row.hi*den) (1600*num):ℝ)/priceScale
  calc
    _ ≤ ((row.hi:ℝ)/1600)/(vacant (r ((row.Z:ℝ)/16)) ∅) := by
      refine div_le_div_of_nonneg_right ?_ (by rw [hv]; positivity)
      linarith
    _ ≤ _ := by
      rw [hv]
      apply (le_div_iff₀ priceScale_real_pos).mpr
      push_cast at hceil
      convert hceil using 1 <;> field_simp <;> ring

/-- One full terminal square endpoint costs at most twelve times the
square mass cap times exp(-L/2). -/
theorem micro_terminal_endpoint {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0<N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    {U : ℝ} (hU : (log N/4)/(vacant (r ((row.Z:ℝ)/16)) ∅) ≤ U) :
    let c := actualCell03 N g row hg hr hN hl hu
    (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) ≤ 12*U*exp (-log N/2) := by
  dsimp only
  let c := actualCell03 N g row hg hr hN hl hu
  let v := activeSurvival N c.Z
  have hv : 0 < v := activeSurvival_pos _ _
  have hv' : 0 < vacant (r c.Z) ∅ := (by norm_num : (0:ℝ)<0.16).trans_le (vacant03 (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2)
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hB : c.Bstar=(N:ℝ)*v/6 := by change (N:ℝ)/6*v=(N:ℝ)*v/6; ring
  have hsqrt : (Nat.sqrt N:ℝ) ≤ exp (log N/2) := by
    have hsq : ((Nat.sqrt N:ℝ))^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have heq : (exp (log N/2))^2 = N := by rw [pow_two,←exp_add,add_halves,exp_log hn]
    nlinarith only [hsq,heq,sq_nonneg ((Nat.sqrt N:ℝ)-exp (log N/2)),exp_pos (log N/2),Nat.cast_nonneg (α:=ℝ) N.sqrt]
  have hE : exp (log N/2)/(N:ℝ)=exp (-log N/2) := by
    calc
      _ = exp (log N/2)/exp (log N) := by rw [exp_log hn]
      _ = _ := by rw [←exp_sub]; congr 1 <;> ring
  have hV : vacant (r c.Z) ∅ ≤ v := active_ge_vacant N c.Z
  have hU' : (log N/4)/v ≤ U := (div_le_div_of_nonneg_left (by positivity) hv' hV).trans hU
  calc
    _ ≤ exp (log N/2)*(2*(log N/4)/c.Bstar) := mul_le_mul_of_nonneg_right hsqrt (by positivity [c.positiveNorm])
    _ = 12*((log N/4)/v)*(exp (log N/2)/(N:ℝ)) := by rw [hB]; field_simp <;> ring
    _ ≤ _ := by rw [hE]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU' (by norm_num)) (exp_pos _).le

theorem micro_restore_endpoint {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    {U : ℝ} (hU : (log N/4)/(vacant (r ((row.Z:ℝ)/16)) ∅) ≤ U) :
    let c := actualCell03 N g row hg hr hN hl hu
    ((baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z))*(log N/4)/c.Bstar ≤ 12*U*exp (-log N/2) := by
  dsimp only
  let c := actualCell03 N g row hg hr hN hl hu
  let v := activeSurvival N c.Z
  have hv : 0 < v := activeSurvival_pos _ _
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hB : c.Bstar=(N:ℝ)*v/6 := by change (N:ℝ)/6*v=(N:ℝ)*v/6; ring
  have hv' : 0 < vacant (r c.Z) ∅ := (by norm_num : (0:ℝ)<0.16).trans_le (vacant03 (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2)
  have hV : vacant (r c.Z) ∅ ≤ v := active_ge_vacant N c.Z
  have hU' : (log N/4)/v ≤ U := (div_le_div_of_nonneg_left (by positivity) hv' hV).trans hU
  have hsqrt : (Nat.sqrt N:ℝ) ≤ exp (log N/2) := by
    have hsq : ((Nat.sqrt N:ℝ))^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have heq : (exp (log N/2))^2 = N := by rw [pow_two,←exp_add,add_halves,exp_log hn]
    nlinarith only [hsq,heq,sq_nonneg ((Nat.sqrt N:ℝ)-exp (log N/2)),exp_pos (log N/2),Nat.cast_nonneg (α:=ℝ) N.sqrt]
  have ⟨_,_,_,_,_,hL,_,hZ,_,_⟩ := micro_parameters hg hr hl hu
  have hL' : log (5000:ℝ) ≤ 21/2 := by
    have hh := SpectralChen.Resolvent.Finite.log_bound (x:=5000) (a:=21) (b:=2) (by decide) (by decide) (by decide +kernel)
    norm_num at hh ⊢
    exact hh
  have hlarge : (5000:ℝ) ≤ exp (log N/2) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ)<5000)).mp (hL'.trans (by linarith))
  have hb : (baseCount N:ℝ) ≤ Nat.sqrt N := by exact_mod_cast baseCount_le_sqrt N
  have hE : (if exp c.Z≤53 then 0 else exp c.Z) ≤ 240 := by
    split
    · norm_num
    · exact hZ
  have hmass : (baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z) ≤
      2*exp (log N/2) := by linarith
  have hratio : exp (log N/2)/(N:ℝ)=exp (-log N/2) := by
    calc
      _ = exp (log N/2)/exp (log N) := by rw [exp_log hn]
      _ = _ := by rw [←exp_sub]; congr 1 <;> ring
  calc
    _ ≤ 2*exp (log N/2)*(log N/4)/c.Bstar :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmass (by positivity)) c.positiveNorm.le
    _ = 12*((log N/4)/v)*(exp (log N/2)/(N:ℝ)) := by rw [hB]; field_simp <;> ring
    _ ≤ _ := by rw [hratio]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU' (by norm_num)) (exp_pos _).le
end Second.Early
