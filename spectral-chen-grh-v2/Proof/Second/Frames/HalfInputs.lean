import Second.Frames.HalfMatrix
import Second.Frames.HalfMass

/-! The genuine half-line samples satisfy the common short and long
supports required by the entire Gram bound. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SignedReflection.Targets

def halfFrame (isG : Bool) (N : ℕ) (hL : 4600 ≤ log N) : AsymFrame :=
  if isG then halfG N hL else halfF N hL

theorem frame_primes (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    (halfFrame b N hL).primes := by cases b <;> simp [halfFrame, halfF_primes,halfG_primes]

theorem frame_nonnegative (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    (halfFrame b N hL).nonnegative := by cases b <;> simp [halfFrame,halfF_nonnegative,halfG_nonnegative]

theorem frame_a (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    0≤(halfFrame b N hL).a ∧ (halfFrame b N hL).a≤1/4 := by
  cases b <;> norm_num [halfFrame,halfF,halfG,AsymFrame.shortLong]

theorem frame_b (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    (halfFrame b N hL).kernel.b = log N := by cases b <;> rfl

def halfZ (N : ℕ) : ℝ := exp (0.089*log N)

theorem frame_factors_gt (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    (∀ q∈(halfFrame b N hL).short, halfZ N < q) ∧
    (∀ r∈(halfFrame b N hL).long₁, halfZ N < r) ∧
    (∀ r∈(halfFrame b N hL).long₂, halfZ N < r) := by
  cases b
  · change (∀ q∈(infinite (log N) hL).short N, halfZ N < q) ∧
      (∀ r∈(infinite (log N) hL).long, halfZ N < r) ∧
      (∀ r∈(infinite (log N) hL).long, halfZ N < r)
    have hq (p : ℕ) (hp : p∈(infinite (log N) hL).short N) : halfZ N < p :=
      (mem_filter.mp hp).2.2.1
    have hr (p : ℕ) (hp : p∈(infinite (log N) hL).long) : halfZ N < p :=
      (exp_le_exp.mpr (by linarith : 0.089*log N ≤ log N/3-1)).trans_lt ((infinite (log N) hL).long_gt hp)
    exact ⟨hq,hr,hr⟩
  · refine ⟨?_,?_,?_⟩
    · intro q hq
      have hh : exp (log N/6)<(q:ℝ) := (mem_filter.mp hq).2.2.1
      exact (exp_le_exp.mpr (by linarith : 0.089*log N ≤ log N/6)).trans_lt hh
    · intro r hr
      exact (exp_le_exp.mpr (by linarith : 0.089*log N ≤ log N/6-1)).trans_lt
        ((middleCell (log N) hL).long_gt hr)
    · intro r hr
      exact (exp_le_exp.mpr (by linarith : 0.089*log N ≤ log N/3-1)).trans_lt
        ((highCell (log N) hL).long_gt hr)

theorem frame_short_subset (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    (halfFrame b N hL).short ⊆ (infinite (log N) hL).short N := by
  cases b
  · exact fun q hq => hq
  · intro q hq
    obtain ⟨h1,hp,hz,hn⟩ := mem_filter.mp hq
    rw [short,infinite_Q]
    exact mem_filter.mpr ⟨h1,hp,(exp_le_exp.mpr (by linarith : 0.089*log N≤log N/6)).trans_lt hz,hn⟩

theorem frame_short_odd (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    ∀ q∈(halfFrame b N hL).short, Odd q :=
  fun p hp => (infinite (log N) hL).short_odd (infinite_z _ hL) N p (frame_short_subset b N hL hp)

theorem frame_short_le (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    ∀ q∈(halfFrame b N hL).short, q ≤ (infinite (log N) hL).Q :=
  fun p hp => (infinite (log N) hL).short_le N p (frame_short_subset b N hL hp)

theorem frame_short_mass (g : GRH) (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    mass (halfFrame b N hL).short ≤ 2 := by
  let L := log N
  let c := infinite L hL
  have hs := frame_short_subset b N hL
  have hh := reciprocal_upper g (u:=0.089*L) (v:=L/3) (by dsimp [L]; linarith)
    (by dsimp [L]; linarith) (c.short N)
  have hsupport : ∀ q∈c.short N, q.Prime ∧ exp (0.089*L)≤(q:ℝ) ∧ (q:ℝ)≤exp (L/3) := by
    intro q hq
    obtain ⟨hq',hz,hy⟩ := SignedReflection.Reciprocal.Main.short_interval hL hq
    have h0 : 0<(q:ℝ) := by exact_mod_cast hq'.pos
    exact ⟨hq',(lt_log_iff_exp_lt h0).mp hz |>.le,(log_le_iff_le_exp h0).mp hy⟩
  have hh' := hh hsupport
  have hratio : (L/3)/(0.089*L) = (1000:ℝ)/267 := by
    have h0 : L≠0 := by dsimp [L]; linarith
    field_simp
    norm_num
  rw [hratio] at hh'
  have hlog : log ((1000:ℝ)/267) ≤ 1.5 := by
    have h4 : log ((1000:ℝ)/267) ≤ log 4 := log_le_log (by norm_num) (by norm_num)
    have h4' : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
    linarith [h4,h4',Real.log_two_lt_d9]
  unfold SpectralChen.Intervals.Fourier.mass
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans ?_
  linarith only [hh',hlog]

theorem frame_spacing (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    spacing (halfFrame b N hL).short (infinite (log N) hL).Q ≤ 4*exp (log N/3) := by
  let c := infinite (log N) hL
  have hh := c.spacing_bound N
  have hQ : (c.Q:ℝ)≤exp (log N/3) := by rw [infinite_Q]; exact Nat.floor_le (exp_pos _).le
  unfold spacing at *
  have hnon (p : ℕ) (hp : p∈c.short N) : 0≤2*(√((c.Q:ℝ)/p)-1) := by
    have h0 : 0<(p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.pos
    have hle : (p:ℝ)≤c.Q := by exact_mod_cast c.short_le N p hp
    have hh : (1:ℝ)≤√((c.Q:ℝ)/p) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      simpa using (one_le_div h0).mpr hle
    linarith
  have hs := frame_short_subset b N hL
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => √((c.Q:ℝ)/p)-1)
    hs (fun p hp hnp => by linarith [hnon p hp])
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤2)).trans ?_
  exact hh.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))

theorem frame_units (b : Bool) (N : ℕ) (hL : 4600 ≤ log N) :
    ∀ i∈(halfFrame b N hL).sample, (prod i).Coprime 15 := by
  intro i hi
  obtain ⟨hq,hrs⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  have hf := frame_primes b N hL
  have hgt := frame_factors_gt b N hL
  have hz : 5≤halfZ N := by unfold halfZ; linarith [add_one_le_exp (0.089*log N)]
  have hunit (p : ℕ) (hp : p.Prime) (hh : halfZ N < p) : p.Coprime 15 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rw [show (15:ℕ)=3*5 by decide,hp.dvd_mul] at hd
    rcases hd with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      rw [he] at hh
      norm_num at hh
      linarith
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      rw [he] at hh
      norm_num at hh
      linarith
  rw [prod,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  exact ⟨⟨hunit i.1 (hf.1 _ hq) (hgt.1 _ hq),hunit i.2.1 (hf.2.1 _ hr) (hgt.2.1 _ hr)⟩,
    hunit i.2.2 (hf.2.2 _ hs) (hgt.2.2 _ hs)⟩

theorem frame_T5 (g : GRH) (b : Bool) (N : ℕ) (hL : 4600 ≤ log N)
    (d : ℕ) [NeZero d] (hcap : (d:ℝ)≤15*(halfU (log N):ℝ)^2) :
    (halfFrame b N hL).T5all d 1 33 := by
  cases b
  · exact halfF_T5all g.complete N hL d hcap
  · exact halfG_T5all g.complete N hL d hcap

end
end Second.Frames



