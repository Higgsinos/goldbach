import Second.Frames.HalfBlocks15
import Second.Frames.BaseMoments15
import Second.Frames.CompactFActual

/-! The grouped absolute nonprincipal Gram entry on the real ordered
sample. The two complete moduli are 3l and 15l at the actual column
radical l, and the conductor moments enter before T8 and T9. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable (c : Cell)

def middleP (J R₂ R₄ x : ℝ) : ℝ := Moment.price (R₂+J*x) J+0.259*max 0 (R₄-R₂^2)

def middleGramMajor (b a J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ) (l : ℕ) : ℝ :=
    3*b/2*exp (-a/2)*(l.totient:ℝ)*
    (4/3*middleP J R₂3 R₄3 (log l)*√(σ+β*exp w/(3*l))+
      8/3*middleP J R₂15 R₄15 (log l)*√(σ+β*exp w/(15*l)))

theorem middle_joint_bound {N U : ℕ} (hN : 0<N) {d e : Finset ℕ}
    (hd : d∈labels 15 N U) (he : e∈labels 15 N U) (hz : 2≤ c.z)
    {a B J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ}
    (ha : a≤ log N) (hB : 0≤ B) (hJ : 0≤ J) (h₂3 : 0≤ R₂3) (h₄3 : 0≤ R₄3)
    (h₂15 : 0≤ R₂15) (h₄15 : 0≤ R₄15) (hσ : 0≤σ) (hβ : 0≤β)
    (h2_3 : B^2+(B+J*log 3)^2≤2*R₂3^2)
    (h4_3 : B^4+(B+J*log 3)^4≤2*R₄3^2)
    (h2_15 : B^2+(B+J*log 3)^2+3*(B+J*log 5)^2+3*(B+J*log 15)^2≤8*R₂15^2)
    (h4_15 : B^4+(B+J*log 3)^4+3*(B+J*log 5)^4+3*(B+J*log 15)^4≤8*R₄15^2)
    (hunit : ∀ i∈c.sample N,(prod i).Coprime 15)
    (hLong : ∀ r∈c.long,r.Coprime (15*level (d∪e)))
    (hT3 : c.T5 (3*level (d∪e)) J B) (hT15 : c.T5 (15*level (d∪e)) J B)
    (hmass : SpectralChen.Intervals.Fourier.mass (c.short N)≤σ)
    (hspacing : SpectralChen.Intervals.Fourier.spacing (c.short N) c.Q≤β*exp w) :
    |jointGram c N halfBase d e-(if d=e then principalOrdered c N d else 0)|≤
      singleWeight d e*middleGramMajor c.b a J R₂3 R₄3 R₂15 R₄15 σ β w (level (d∪e)) := by
  let l:=level (d∪e)
  have hd' : d∈labels (level halfBase) N U := by rwa [halfBase_level]
  have he' : e∈labels (level halfBase) N U := by rwa [halfBase_level]
  have hl:=level_pos (union_primes hd' he')
  letI : NeZero l:=⟨hl.ne'⟩
  letI : NeZero (3*l):=⟨mul_ne_zero (by decide) hl.ne'⟩
  letI : NeZero (15*l):=⟨mul_ne_zero (by decide) hl.ne'⟩
  have hc15 : Nat.Coprime 15 l := by simpa [halfBase_level] using union_level_coprime hd' he'
  have hc3 : Nat.Coprime 3 l := hc15.of_dvd_left (by decide)
  have ho:=union_level_odd hd' he'
  have h3 : ∀ p∈halfBase,3≤ p := by
    intro p hp
    have h : p=3∨p=5 := by simpa [halfBase] using hp
    omega
  have hunit' : ∀ i∈c.sample N,(prod i).Coprime (level halfBase) := by simpa [halfBase_level] using hunit
  have hmat:=joint_nonprincipal_weighted c N hN halfBase_primes hd' he' (halfAlpha_pos N) hunit' h3
  let F (ψ : LocalFamily halfBase) := ∑ χ∈univ.filter (fun χ : Family d e=>ψ≠(fun _=>1)∨χ≠tensorPrincipal d e),‖jointMoment c N halfBase d e ψ χ‖
  change _ ≤ singleWeight d e/((N:ℝ)/6)*(∑ ψ : LocalFamily halfBase,majorBase halfBase ψ*F ψ) at hmat
  rw [majorBase_complete_blocks,halfBlock_weights] at hmat
  dsimp [F] at hmat
  rw [complete_joint_block c halfBase_primes hd' he' hunit',block3_level,
    complete_joint_block c halfBase_primes hd' he' hunit',block15_level] at hmat
  have hT3' := complete_group_price (k:=3) (l:=l) (N:=N) c hN hz hc3 ((show Odd 3 by decide).mul ho)
    (fun r hr=>(hLong r hr).of_dvd_right (mul_dvd_mul (by decide : 3∣15) (dvd_refl l)))
    hJ hB h₂3 h₄3 hT3 ((base_moment3 hB hJ 2).trans (by rw [show Nat.totient 3=2 by decide]; exact_mod_cast h2_3))
    ((base_moment3 hB hJ 4).trans (by rw [show Nat.totient 3=2 by decide]; exact_mod_cast h4_3))
  have hT15' := complete_group_price (k:=15) (l:=l) (N:=N) c hN hz hc15 ((show Odd 15 by decide).mul ho)
    hLong hJ hB h₂15 h₄15 hT15 ((base_moment15 hB hJ 2).trans (by rw [show Nat.totient 15=8 by decide]; exact_mod_cast h2_15))
    ((base_moment15 hB hJ 4).trans (by rw [show Nat.totient 15=8 by decide]; exact_mod_cast h4_15))
  have hS : 0 ≤ singleWeight d e := by unfold singleWeight colH; exact prod_nonneg fun _ _=>by unfold localH; positivity
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hb:=c.bpos
  have hA:=add_le_add (mul_le_mul_of_nonneg_left hT3' (by norm_num : (0:ℝ)≤2/3))
    (mul_le_mul_of_nonneg_left hT15' (by norm_num : (0:ℝ)≤1/3))
  rw [Nat.totient_mul hc3,Nat.totient_mul hc15,show Nat.totient 3=2 by decide,show Nat.totient 15=8 by decide,Nat.cast_mul,Nat.cast_mul] at hA
  have hcost (k : ℕ) : c.cost N k≤√(σ+β*exp w/k) := by
    unfold cost
    exact sqrt_le_sqrt (add_le_add hmass (div_le_div_of_nonneg_right hspacing (Nat.cast_nonneg _)))
  have hroot : √(N:ℝ)/((N:ℝ)/6)≤6*exp (-a/2) := by
    have he : √(N:ℝ)=exp (log N/2) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
      rw [sq_sqrt hN'.le,pow_two,←exp_add,show log (N:ℝ)/2+log N/2=log N by ring,exp_log hN']
    have h :=exp_le_exp.mpr (show -log (N:ℝ)/2≤ -a/2 by linarith)
    have hh : √(N:ℝ)/((N:ℝ)/6)=6*exp (-log (N:ℝ)/2) := by
      have hident : √(N:ℝ)/((N:ℝ)/6)=6/√(N:ℝ) := by
        field_simp [show √(N:ℝ)≠0 by positivity,hN'.ne']
        nlinarith only [sq_sqrt hN'.le]
      rw [hident,he,neg_div,exp_neg]
      ring
    rw [hh]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hp3 : 0≤ middleP J R₂3 R₄3 (log l) := by unfold middleP Moment.price; have h:=log_natCast_nonneg l; positivity
  have hp15 : 0≤ middleP J R₂15 R₄15 (log l) := by unfold middleP Moment.price; have h:=log_natCast_nonneg l; positivity
  refine hmat.trans ((mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_)
  change _ ≤ singleWeight d e*middleGramMajor c.b a J R₂3 R₄3 R₂15 R₄15 σ β w l
  unfold middleGramMajor
  have hg : 4/3*c.cost N (3*l)*middleP J R₂3 R₄3 (log l)+8/3*c.cost N (15*l)*middleP J R₂15 R₄15 (log l)≤
      4/3*√(σ+β*exp w/(3*l))*middleP J R₂3 R₄3 (log l)+8/3*√(σ+β*exp w/(15*l))*middleP J R₂15 R₄15 (log l) := by
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcost (3*l)) (by norm_num : (0:ℝ)≤4/3)) hp3
    have h15:= mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcost (15*l)) (by norm_num : (0:ℝ)≤8/3)) hp15
    push_cast at h3 h15
    exact add_le_add h3 h15
  have hnon : 0≤4/3*c.cost N (3*l)*middleP J R₂3 R₄3 (log l)+8/3*c.cost N (15*l)*middleP J R₂15 R₄15 (log l) := by unfold cost; positivity
  have hprod :=mul_le_mul hroot hg hnon (by positivity : 0≤6*exp (-a/2))
  have h :=mul_le_mul_of_nonneg_left hprod (show 0 ≤ singleWeight d e*c.b/4*(l.totient:ℝ) by positivity)
  unfold middleP Moment.price at h ⊢
  convert h using 1 <;> push_cast <;> ring

end
end Second.Frames

