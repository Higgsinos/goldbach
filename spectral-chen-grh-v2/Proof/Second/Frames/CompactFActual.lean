import Second.Frames.CompactPhysical
import Second.Frames.CompactFWindow
import Second.Frames.CompactCells
import Second.Rows.Reflection
import SpectralChen.Reflection.GlobalOrderedShort
import SpectralChen.Reflection.GlobalOrderedGridClock

/-! The actual compact qHH sample with every long factor estimated under
GRH and the short factor at the physical column modulus. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

variable (c : Cell)

theorem compactF_units (N : ℕ) (hz : 5≤c.z) (hlo : c.Z≤c.lo) :
    ∀ i∈c.sample N,(prod i).Coprime 15 := by
  intro i hi
  obtain ⟨hq,hrs⟩:=mem_product.mp hi
  obtain ⟨hr,hs⟩:=mem_product.mp hrs
  have hunit (p : ℕ) (hp : p.Prime) (hh : c.z<(p:ℝ)) : p.Coprime 15 := by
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
  have hlong (p : ℕ) (hp : p∈c.long) : c.z<(p:ℝ) := (exp_le_exp.mpr hlo).trans_lt (c.long_gt hp)
  rw [prod,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  exact ⟨⟨hunit i.1 (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2.1,
      hunit i.2.1 (mem_filter.mp hr).2.1 (hlong _ hr)⟩,hunit i.2.2 (mem_filter.mp hs).2.1 (hlong _ hs)⟩

theorem compactF_allT5 (g : GRH) (N : ℕ) (hh : c.h=1/64) (hu : 35.8≤c.lo)
    (hv : c.Y≤c.U) (hr : c.hi≤1.81*c.lo) {H : ℝ} (hcap : H+3.402<3*c.lo)
    (m : ℕ) (hm : NeZero m) (h : (m:ℝ)≤15*exp H) :
    (AsymFrame.shortLong c N).T5all m 0.5 0.60 := by
  letI := hm
  have hlog : log 15≤3.402 := by
    have h:=log_le_log (by norm_num : (0:ℝ)<15) (by norm_num : (15:ℝ)≤2^4)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hcap' : (m:ℝ)<(exp c.lo)^3 := by
    have he : 15*exp H=exp (log 15+H) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<15)]
    rw [←exp_nat_mul]
    exact h.trans_lt (by rw [he]; apply exp_lt_exp.mpr; push_cast; linarith)
  intro τ χ hχ
  have ht:=finite_actual_T5 c g hh hu hv hr hcap' τ χ hχ
  exact ⟨ht,ht⟩

theorem compactF_actual_mass (g : GRH) {N U : ℕ} (hN : 0<N) (heven : 2∣N)
    {a H M σ : ℝ} (ha : a≤log N) (hb : log N≤c.b) (hh : c.h=1/64)
    (hZ : 9.875≤c.Z) (hz : 19000≤c.z) (hlo : c.Z≤c.lo)
    (hgeom : 35.8≤c.lo ∧ c.Y≤c.U ∧ c.hi≤1.81*c.lo ∧ 20.375≤c.b-2*c.Y)
    (hbound : log N≤12*c.Z) (hH : 0≤H) (hcap : H+3.402<3*c.lo)
    (hU : 16000000≤U) (hUz : c.z≤U) (hu : (U:ℝ)^2≤exp H)
    (hMpos : 0<M) (hσ : 0≤σ) (hM : c.L N (fun _=>1)≤(N:ℝ)/6*M)
    (hshort : (∑ q∈c.short N,1/(q:ℝ))≤σ) :
    c.L N (reflectedPrime N U)/(((N:ℝ)/6)*V N c.z)≤
      ((1.322/0.738)*c.Z/(log U+2.03))*
      ((M+6*c.b*Moment.price (0.60+0.5*(H+3.402)) 0.5*exp (H-a/2)*
        √(σ*0.17^2+0.12*exp (c.b-2*c.Y-H)*compactHS U))/(1-3/(c.z-1))^2) := by
  let f:=AsymFrame.shortLong c N
  let A:=6*c.b*Moment.price (0.60+0.5*(H+3.402)) 0.5*exp (H-a/2)
  let β:=0.12*exp (c.b-2*c.Y-H)
  have hf : f.nonnegative := ⟨by norm_num [f,AsymFrame.shortLong],fun p _=>(c.G_bounds _).1,fun p _=>(c.G_bounds _).1⟩
  have hpr : f.primes := ⟨fun p hp=>(mem_filter.mp hp).2.1,fun p hp=>(mem_filter.mp hp).2.1,fun p hp=>(mem_filter.mp hp).2.1⟩
  have hA : 0≤A := by unfold A Moment.price; have h:=c.bpos; positivity
  have hβ : 0≤β := by unfold β; positivity
  have hmass : (∑ i∈f.sample,f.density N i)/((N:ℝ)/6)≤M := by
    change (∑ i∈c.sample N,(AsymFrame.shortLong c N).density N i)/((N:ℝ)/6)≤M
    simp only [AsymFrame.shortLong_density]
    have he : (∑ i∈c.sample N,c.density N i)=c.L N (fun _=>1) := by simp [L]
    rw [he,div_le_iff₀ (by positivity : 0<(N:ℝ)/6)]
    simpa [mul_comm] using hM
  have hV1 : 0.738/c.Z≤V 1 c.z := (Grid.v_lower g hZ).trans (Grid.v_le_V hZ 1)
  have hq : ∀ q∈f.short,c.z<(q:ℝ) := fun q hq=>(mem_filter.mp hq).2.2.1
  have hlong : ∀ p∈c.long,c.z<(p:ℝ) := fun p hp=>(exp_le_exp.mpr hlo).trans_lt (c.long_gt hp)
  have hentry (d : Finset ℕ) (hd : d∈labels 15 N U) (e : Finset ℕ) (he : e∈labels 15 N U) :
      |f.jointGram N halfBase d e-(if d=e then f.principalOrdered N d else 0)|≤compactError U A σ β d e := by
    have ht:=compact_entry f (Q:=c.Q) hN (show 0<U by omega) ha rfl (by norm_num [f,AsymFrame.shortLong]) hpr
      (by norm_num : 0≤(0.5:ℝ)) (by norm_num : 0≤(0.60:ℝ)) hσ (by norm_num : 0≤(0.12:ℝ)) hH hu
      (c.short_odd (by linarith : 2≤c.z) N) (c.short_le N) hshort
      (c.spacing_S08 g hgeom.2.2.2 (by linarith) N) (compactF_units c N (by linarith) hlo)
      (compactF_allT5 c g N hh hgeom.1 hgeom.2.1 hgeom.2.2.1 hcap) hd he
    have he : 24*f.a*f.kernel.b*Moment.price (0.60+0.5*(H+3.402)) 0.5*exp (H-a/2)=A := by
      change 24*(1/4)*c.b*Moment.price (0.60+0.5*(H+3.402)) 0.5*exp (H-a/2)=_
      dsimp [A]
      ring
    rw [he] at ht
    exact ht
  have hh:=compact_reflected_mass f hN heven (show 0<c.Z by linarith) hz hbound hU hUz hV1 hf hpr
    hMpos hA hσ hβ hmass hq hlong hlong hentry
  have he : c.L N (reflectedPrime N U)=f.largeMass N U := by
    unfold AsymFrame.largeMass AsymFrame.selected f
    rw [AsymFrame.shortLong_sample,sum_filter]
    unfold L reflectedPrime
    apply sum_congr rfl
    intro i hi
    rw [AsymFrame.shortLong_density]
    split_ifs <;> ring
  rw [he]
  exact hh

end
end Second.Frames
