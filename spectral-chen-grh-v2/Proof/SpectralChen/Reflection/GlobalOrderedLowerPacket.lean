import SpectralChen.Reflection.GlobalOrderedLowerFees
/-! The T5 and T9 prices for S04 and S05, using Z = 4.875 on S05.
The old PacketGrid budget fields play no role in these estimates. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Real SignedReflection.Targets SpectralChen.Intervals.Fourier
open Lower (Row Quote J Matches quote)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def current : List Row := Lower.rows.map (fun p =>
  if 20000 ≤ p.lo then {p with iz := 78} else p)

def fits (p : Row) (f : Fee) := 80 ≤ f.i ∧ f.i ≤ f.j ∧
  f.i = 2*p.iz ∧ 25*f.j+100*p.iy = 2*p.hi

instance (p : Row) (f : Fee) : Decidable (fits p f) := by unfold fits; infer_instance

def approved (p : Row) := decide (Lower.good p (quote p)) &&
    fees.any (fun f => decide (fits p f))

theorem full : current.length = 146 ∧ current.all approved = true := by decide +kernel

variable {c : Cell} {p : Row} {f : Fee}

theorem ticket (hp : p ∈ current) : Lower.good p (quote p) ∧ ∃ f ∈ fees, fits p f := by
  have h := List.all_eq_true.mp full.2 p hp
  simpa only [approved,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] using h

theorem T5 (g : GRH) (hp : p ∈ current) (hm : Matches c p) (d : ℕ) :
    c.T5 d (J (quote p)) 0.961 := by
  obtain ⟨hu,hU,hv,hr,L,hL⟩ := Lower.verified_price hm (ticket hp).1
  exact c.lower_T5 g hm.1 hu hU hv hr hL (by unfold J;linarith only) le_rfl d

theorem geometry (hf : fits p f) (hm : Matches c p) :
    (f.i:ℝ)/32 = c.Z ∧ c.b-2*c.Y = (f.j:ℝ)/32 := by
  obtain ⟨_,_,hi,hj⟩ := hf
  obtain ⟨_,hb,hy,hz⟩ := hm
  have he := congrArg (fun n : ℕ => (n:ℝ)) hj
  rw [hb,hy,hz,hi]
  push_cast at he ⊢
  constructor <;> linarith only [he]

theorem T9 (g : GRH) (ht : f ∈ fees) (hf : fits p f) (hm : Matches c p) (N : ℕ) :
    Fourier.mass (c.short N) ≤ (f.m:ℝ)/10^9 ∧
    spacing (c.short N) c.Q ≤ (f.d:ℝ)/10^9*exp (c.b-2*c.Y) := by
  obtain ⟨hz,hy⟩ := geometry hf hm
  have h := List.all_eq_true.mp prices f ht
  rw [correct,decide_eq_true_eq] at h
  rw [← h.1,← h.2,hy]
  exact bounds g hf.1 hf.2.1 hz.le hy.le N

theorem F1 (g : GRH) (hp : p ∈ current) (ht : f ∈ fees) (hf : fits p f) (hm : Matches c p)
    {N d : ℕ} {X : ℝ} (hn : 4 ≤ N) (hX : 2 ≤ X) (hY : X ≤ exp c.lo)
    (hd : d ∣ Cell.P X) (hc : N.Coprime d) :
    |c.L N (Cell.residue N d) - c.L N (Cell.reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) *
        √((f.m:ℝ)/10^9 + (f.d:ℝ)/10^9*exp (c.b-2*c.Y)/d) *
        Moment.price (0.961+J (quote p)*log d) (J (quote p)) := by
  have hj : 0 ≤ J (quote p) := by unfold J; positivity
  have hz : 2 ≤ c.z := by
    have he : (80:ℝ) ≤ f.i := by exact_mod_cast hf.1
    unfold Cell.z
    linarith only [he,(geometry hf hm).1,add_one_le_exp c.Z]
  have hb := c.bpos
  have hv := V_pos N c.z
  have hl := log_natCast_nonneg d
  have hpr : 0 ≤ Moment.price (0.961+J (quote p)*log d) (J (quote p)) := by
    unfold Moment.price
    positivity
  obtain ⟨h₁,h₂⟩ := T9 g ht hf hm N
  refine (c.F1_modulus hn hz hX hY hd hc hj (by norm_num : (0:ℝ) ≤ 0.961) (T5 g hp hm d)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _))))
    (by positivity)) hpr

end SpectralChen.Intervals.Rows.Ordered.Shell
