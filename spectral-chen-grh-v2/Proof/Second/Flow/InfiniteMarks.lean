import Second.Flow.ActualInfinite
import Second.Rows.Assembly
import Second.Rows.StarMarks
import SpectralChen.Transfer.GlobalResolventPrices
import Chen.Estimates.Common.ReciprocalShift

namespace Second.Flow

open Finset Real
open Second.Rows
open Second.Rows.ActualDensity
open SignedReflection.Targets
open SpectralChen.Resolvent (start points x)
open SpectralChen.Resolvent.Prices (num edge idx cost test_result sum_cost log_ratio)
open scoped Classical
noncomputable section

lemma activeSurvival_eq_V (N : ℕ) (Z : ℝ) :
    activeSurvival N Z = SpectralChen.Intervals.Rows.V N (exp Z) := by
  let A := (univ : Finset (I Z)).filter fun p => active N Z p
  have he : activeSurvival N Z = ∏ p ∈ A, Second.Flow.weight (r Z) p false := by
    unfold activeSurvival A
    rw [prod_filter]
  rw [he,actual_weight_product]
  have hA : A.image Subtype.val =
      (range (⌊exp Z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have hs := mem_filter.mp q.property
      exact mem_filter.mpr ⟨hs.1,hs.2.1,hs.2.2,(mem_filter.mp hq).2⟩
    · intro hp
      obtain ⟨hr,hp,h3,hd⟩ := mem_filter.mp hp
      have hm : p ∈ lowPrimes Z := mem_filter.mpr ⟨hr,hp,h3⟩
      exact mem_image.mpr ⟨⟨p,hm⟩,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  rw [hA]
  rfl

lemma infinite_idx_check (j : ℕ) (hj : j<64) :
    2683617*idx j+5000*num (j+1) ≤ 5000*95232 := by
  interval_cases j <;> decide

lemma infinite_idx_height (j : ℕ) (hj : j<64) {N q : ℕ} (hL : 4600 ≤ log N)
    (hq : log q ≤ edge (j+1)*log N) :
    x (idx j) ≤ infiniteHeight N q/((10051/10000:ℝ)*infiniteZ N) := by
  have h := infinite_idx_check j hj
  have h' : (2683617:ℝ)*idx j+5000*num (j+1) ≤ 5000*95232 := by exact_mod_cast h
  unfold x infiniteHeight infiniteZ edge at *
  have hL0 : 0<log N := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hR : (idx j:ℝ)/32*((10051/10000:ℝ)*(89/1000)) ≤ 496/1000-(num (j+1):ℝ)/192000 := by linarith
  have hh := mul_le_mul_of_nonneg_right hR hL0.le
  linarith only [hh,hq]

def markBin (N j : ℕ) : Finset ℕ :=
  (activeBand N (infiniteZ N) (log N/3)).filter fun q =>
    edge j*log N < log q ∧ log q ≤ edge (j+1)*log N

lemma markBin_subset (N j : ℕ) : markBin N j ⊆ activeBand N (infiniteZ N) (log N/3) := filter_subset _ _

lemma markBin_disjoint {N j k : ℕ} (hL : 4600 ≤ log N) (hne : j ≠ k) :
    Disjoint (markBin N j) (markBin N k) := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
  obtain ⟨h3,h4⟩ := (mem_filter.mp hq).2
  have hL0 : 0 ≤ log N := by linarith
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := mul_le_mul_of_nonneg_right (SpectralChen.Resolvent.Prices.edge_mono.monotone (show j+1≤k by omega)) hL0
    linarith
  · have hm := mul_le_mul_of_nonneg_right (SpectralChen.Resolvent.Prices.edge_mono.monotone (show k+1≤j by omega)) hL0
    linarith

lemma markBin_cover_at (N : ℕ) (hL : 4600 ≤ log N) (m : ℕ) :
    (range m).biUnion (markBin N) =
      (activeBand N (infiniteZ N) (log N/3)).filter (fun q : ℕ => log q ≤ edge m*log N) := by
  have hL0 : 0 ≤ log N := by linarith
  induction m with
  | zero =>
    simp only [range_zero,biUnion_empty]
    symm
    apply filter_eq_empty_iff.mpr
    intro q hq hp
    have hlow := (mem_filter.mp (mem_filter.mp hq).1).2.2.2
    rw [SpectralChen.Resolvent.Prices.edge_left] at hp
    unfold infiniteZ at hlow
    linarith
  | succ m ih =>
    rw [Finset.range_add_one,biUnion_insert,ih]
    ext p
    simp only [mem_union,markBin,mem_filter]
    have hm := mul_le_mul_of_nonneg_right (SpectralChen.Resolvent.Prices.edge_mono.monotone (Nat.le_succ m)) hL0
    constructor
    · rintro (⟨hA,h1,h2⟩|⟨hA,hB⟩)
      · exact ⟨hA,h2⟩
      · exact ⟨hA,hB.trans hm⟩
    · rintro ⟨hA,hb⟩
      by_cases hp : log p ≤ edge m*log N
      · exact Or.inr ⟨hA,hp⟩
      · exact Or.inl ⟨hA,lt_of_not_ge hp,hb⟩

lemma markBin_cover (N : ℕ) (hL : 4600 ≤ log N) :
    (range 64).biUnion (markBin N) = activeBand N (infiniteZ N) (log N/3) := by
  rw [markBin_cover_at N hL,SpectralChen.Resolvent.Prices.edge_right]
  apply filter_true_of_mem
  intro q hq
  have h := (mem_filter.mp hq).2
  linarith

lemma markBin_mass (G : GRH) (N j : ℕ) (hL : 4600 ≤ log N) :
    (∑ q ∈ markBin N j, 1/((q:ℝ)-1)) ≤
      log (edge (j+1)/edge j)+1/1000000000000 := by
  have hL0 : 0 < log N := by linarith
  have h0 : 400 ≤ edge j*log N := by
    have h := SpectralChen.Resolvent.Prices.edge_mono.monotone (Nat.zero_le j)
    rw [SpectralChen.Resolvent.Prices.edge_left] at h
    nlinarith only [mul_le_mul_of_nonneg_right h hL0.le,hL]
  have hm := SignedReflection.Reciprocal.t2_minus_one G h0
    (mul_le_mul_of_nonneg_right (SpectralChen.Resolvent.Prices.edge_mono.monotone (Nat.le_succ j)) hL0.le)
    (markBin N j) (by
      intro p hp
      obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
      have hpr := (mem_filter.mp ((mem_filter.mp ((mem_filter.mp hp).1)).1)).2.1
      have hp0 : 0<(p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,((lt_log_iff_exp_lt hp0).mp h1).le,(log_le_iff_le_exp hp0).mp h2⟩)
  rw [show edge (j+1)*log N/(edge j*log N)=edge (j+1)/edge j by field_simp [hL0.ne']] at hm
  exact hm


lemma markBin_read_one (G : GRH) {N q j : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 4600 ≤ log N) (hj : j<64) (hq : q ∈ markBin N j) :
    starProgression N (infiniteZ N) q (fun t => lowV ((log N)^2*K (N-t) (infiniteZ N))) /
        (((N:ℝ)/6)*activeSurvival N (infiniteZ N)) ≤
      (1+1.005*((points false (idx j):ℝ)/1000000000))/((q:ℝ)-1) := by
  obtain ⟨hqA,_,hqlog⟩ := mem_filter.mp hq
  obtain ⟨hqp,hqu⟩ := mem_filter.mp hqA
  obtain ⟨hqr,hpr,hnd,hqbig⟩ := mem_filter.mp hqp
  have hq0 : 0 < q := hpr.pos
  have hX : 0 ≤ infiniteHeight N q := by unfold infiniteHeight; linarith
  have hQnum : q.primeFactors.card ≤ 2 := by simp [Nat.Prime.primeFactors hpr]
  have hQbig : ∀ p ∈ q.primeFactors, infiniteZ N < log p := by
    rw [Nat.Prime.primeFactors hpr]
    intro p hp
    simpa only [mem_singleton.mp hp] using hqbig
  have hc := ((hpr.coprime_iff_not_dvd).mpr hnd).symm
  obtain ⟨hlo,hhi,_,_⟩ := test_result j hj
  have hr := infinite_V_reading G hN hNpos hq0 hL hX hQnum hQbig hc (idx j) hlo hhi
    (infinite_idx_height j hj hL hqlog)
  have hmin : 1 ≤ points false (idx j) := by interval_cases j <;> decide
  have hmin' : (1:ℝ) ≤ points false (idx j) := by exact_mod_cast hmin
  have he : (q.totient:ℝ) = (q:ℝ)-1 := by rw [Nat.totient_prime hpr, Nat.cast_sub hq0]
    <;> norm_num
  have hp1 : 0 < (q:ℝ)-1 := by
    have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
    linarith
  rw [le_div_iff₀ hp1]
  rw [he,mul_div_assoc] at hr
  rw [mul_comm] at hr
  linarith only [hr,hmin']

def markedV (N q : ℕ) : ℝ :=
  starProgression N (infiniteZ N) q (fun t => lowV ((log N)^2*K (N-t) (infiniteZ N))) /
    (((N:ℝ)/6)*activeSurvival N (infiniteZ N))

lemma infinite_mark_sum (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 4600 ≤ log N) :
    (∑ q ∈ activeBand N (infiniteZ N) (log N/3), max 0 (markedV N q)) / 2 ≤ 0.797726086 := by
  rw [sum_div,←markBin_cover N hL, sum_biUnion (fun j hj k hk hne => markBin_disjoint hL hne),
    ←sum_cost]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [←sum_div]
  have h := sum_le_sum (s:=markBin N j) (fun q hq => show max 0 (markedV N q) ≤
      (1+1.005*((points false (idx j):ℝ)/1000000000))/((q:ℝ)-1) by
    have hpr := (mem_filter.mp ((mem_filter.mp ((mem_filter.mp hq).1)).1)).2.1
    have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
    apply max_le (by positivity)
    exact markBin_read_one G hN hNpos hL hj' hq)
  have hmass := markBin_mass G N j hL
  have hc : 0 ≤ (1+1.005*((points false (idx j):ℝ)/1000000000)) := by positivity
  calc
    _ ≤ (∑ q ∈ markBin N j, (1+1.005*((points false (idx j):ℝ)/1000000000))/((q:ℝ)-1))/2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = (1+1.005*((points false (idx j):ℝ)/1000000000))*(∑ q ∈ markBin N j, 1/((q:ℝ)-1))/2 := by
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hmass.trans (add_le_add_left (log_ratio j) _)) hc) (by norm_num)).trans ?_
      exact (test_result j hj').2.2.2

lemma infinite_unmarked (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 4600 ≤ log N) :
    1-0.000616 ≤
      starProgression N (infiniteZ N) 1 (fun t => lowF ((log N)^2*K (N-t) (infiniteZ N))) /
        (((N:ℝ)/6)*activeSurvival N (infiniteZ N)) := by
  have hX : 0 ≤ infiniteHeight N 1 := by unfold infiniteHeight; simp; linarith
  have hs : x 177 ≤ infiniteHeight N 1/((10051/10000:ℝ)*infiniteZ N) := by
    unfold x infiniteHeight infiniteZ
    simp only [Nat.cast_one,log_one,sub_zero]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h := infinite_F_reading G hN hNpos (by decide : 0<(1:ℕ)) hL hX (by simp) (by simp) (by simp)
    177 (by decide) (by decide) hs
  have hh : points true 177=612550 := by decide
  norm_num only [Nat.totient_one,Nat.cast_one,one_mul,hh,Nat.cast_ofNat] at h
  linarith

end
end Second.Flow