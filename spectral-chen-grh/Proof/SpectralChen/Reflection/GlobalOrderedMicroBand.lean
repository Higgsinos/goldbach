import SpectralChen.Reflection.GlobalOrderedMicroRows
/-! Application to actual short and long character factors on S03. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SignedReflection.Targets SpectralChen.Intervals.Fourier
open Lower (Row J)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {c : Cell} {p : Row}

theorem ticket (hp : p ∈ current) : good p (quote p) ∧
    80 ≤ 2*p.iz ∧ 2*p.iz ≤ j p ∧ 25*j p+100*p.iy = 2*p.hi ∧
    Shell.M (2*p.iz) (j p) = p.s ∧ Shell.D (2*p.iz) (j p) = p.o ∧
    500*((quote p).a+(quote p).b) = p.t ∧ intercept p = p.deficit := by
  simpa only [verified,Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp full.2 p hp

theorem T5' (g : GRH) (hp : p ∈ current) (hm : Matches c p) (d : ℕ) :
    c.T5 d ((p.t:ℝ)/10^9) ((p.deficit:ℝ)/10^9) := by
  obtain ⟨h,-,-,-,-,-,ht,hb⟩ := ticket hp
  obtain ⟨hu,hU,hr,hi,hj,hi',hj',L,hL⟩ := verified_price hm h
  rw [← ht,← hb]
  refine c.micro_T5 g hm.1 hu hU hi hj hi'.le hj'.le hr hL ?_
    (by linarith only [intercept_le p]) d
  push_cast
  linarith only

theorem T9 (g : GRH) (hp : p ∈ current) (hm : Matches c p) (N : ℕ) :
    Fourier.mass (c.short N) ≤ (p.s:ℝ)/10^9 ∧
    spacing (c.short N) c.Q ≤ (p.o:ℝ)/10^9*exp (c.b-2*c.Y) := by
  obtain ⟨-,hi,hj,he,hs,hd,-⟩ := ticket hp
  have hz : ((2*p.iz:ℕ):ℝ)/32 ≤ c.Z := by
    rw [hm.2.2.2]
    push_cast
    linarith only
  have hy : c.b-2*c.Y = (j p:ℝ)/32 := by
    replace he := congrArg (fun n : ℕ => (n:ℝ)) he
    rw [hm.2.1,hm.2.2.1]
    push_cast at he
    linarith only [he]
  rw [← hs,← hd,hy]
  exact Shell.bounds g hi hj hz hy.le N

theorem F1 (g : GRH) (hp : p ∈ current) (hm : Matches c p)
    {N d : ℕ} {X : ℝ} (hn : 4 ≤ N) (hX : 2 ≤ X) (hY : X ≤ exp c.lo)
    (hd : d ∣ Cell.P X) (hc : N.Coprime d) :
    |c.L N (Cell.residue N d) - c.L N (Cell.reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) *
        √((p.s:ℝ)/10^9 + (p.o:ℝ)/10^9*exp (c.b-2*c.Y)/d) *
        Moment.price ((p.deficit:ℝ)/10^9+(p.t:ℝ)/10^9*log d) ((p.t:ℝ)/10^9) := by
  have hz : 2 ≤ c.z := by
    have he : (80:ℝ) ≤ 2*p.iz := by exact_mod_cast (ticket hp).2.1
    unfold Cell.z
    linarith only [he,hm.2.2.2,add_one_le_exp c.Z]
  have hb := c.bpos
  have hv := V_pos N c.z
  have hl := log_natCast_nonneg d
  have hpr : 0 ≤ Moment.price ((p.deficit:ℝ)/10^9+(p.t:ℝ)/10^9*log d)
      ((p.t:ℝ)/10^9) := by
    unfold Moment.price
    positivity
  obtain ⟨h₁,h₂⟩ := T9 g hp hm N
  refine (c.F1_modulus hn hz hX hY hd hc (by positivity : 0 ≤ (p.t:ℝ)/10^9)
    (by positivity : 0 ≤ (p.deficit:ℝ)/10^9) (T5' g hp hm d)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _))))
    (by positivity)) hpr

end SpectralChen.Intervals.Rows.Ordered.Micro
