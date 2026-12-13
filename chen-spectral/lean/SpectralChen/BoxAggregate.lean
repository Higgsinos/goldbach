import SpectralChen.BoxInputs

/-!
# Addition of the low and high conductor ranges

The high range is summed with the complementary divisor fixed.
The low range contains the discrepancies in restoring omitted primes
at the two selected characters.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter Mixed
open scoped Classical ComplexConjugate

variable {N Q q : ℕ} {δ B Z W : ℝ} {S : Star N Q} {f : ℕ → ℝ}

def highCost (N Q q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ q.divisors.attach with Q < r.val,
    (∑ ξ ∈ primitiveChars r.val, ‖sample N (q/r.val) f r.val ξ‖) / q.totient

def lowCost (S : Star N Q) (q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ q.divisors.attach with ¬Q < r.val,
    (∑ ξ ∈ primitiveChars r.val, ‖defect S f q r.val ξ‖) / q.totient

theorem split_cost (p : Inputs N Q Z W δ B S) (hq : q ∈ moduli N) (f : ℕ → ℝ) :
    |residual S f q| ≤ highCost N Q q f + lowCost S q f := by
  have hn : 1 < N := (by have := p.hn; omega)
  have hp := mem_Icc.mp (mem_filter.mp hq).1
  have ht : 1 ≤ Q := by
    rw [p.hq]
    exact Nat.le_floor (by simpa using one_le_pow₀ p.toFrame.zone (n:=40))
  refine (residual_bound hn hq S f).trans ?_
  rw [primitiveTotal]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_div, ← sum_filter_add_sum_filter_not _ (fun r => Q < r.val)]
  refine add_le_add (sum_le_sum ?_) (sum_le_sum fun r _ =>
    div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity))
  intro r hr
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro χ _
  have h₁ := (mem_filter.mp hr).2
  have hs : ¬selected S r.val χ := by
    rintro (h|h)
    · omega
    · have he : r.val = S.r := congrArg Sigma.fst h
      have hd := Nat.dvd_of_mem_divisors r.property
      rw [he] at hd
      exact h₁.not_ge (he.le.trans (S.active hp.1 hp.2 hd).2.1)
  rw [defect,mainTerm,ite_eq_right hs,sub_zero,phaseSum,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem low_total (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, lowCost S q f) ≤ 3*N/Z^117 := by
  have hz := p.toFrame.zpos
  have ht : (Q:ℝ) ≤ Z^40 := by rw [p.hq]; exact Nat.floor_le (by positivity)
  have hm : moduli N ⊆ Icc 1 N := filter_subset _ _
  calc
    _ ≤ ∑ q ∈ moduli N, 1/(q.totient:ℝ) * (3*N/Z^118) := by
      refine sum_le_sum fun q hq => ?_
      let T := q.divisors.attach.filter (fun r => ¬Q < r.val)
      have hc : (T.card:ℝ) ≤ Z^40 := by
        rw [← card_image_of_injective T Subtype.val_injective]
        refine card_real _ (by positivity) fun i hi => ?_
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
        exact ⟨Nat.pos_of_mem_divisors r.property,(Nat.cast_le.mpr
          (le_of_not_gt (mem_filter.mp hr).2)).trans ht⟩
      rw [lowCost, ← sum_div, one_div,inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ ∑ _ ∈ T, Z^40*(3*N/Z^198) := by
          refine sum_le_sum fun r hr => ?_
          have hQ := le_of_not_gt (mem_filter.mp hr).2
          let _ : NeZero r.val := ⟨(Nat.pos_of_mem_divisors r.property).ne'⟩
          have hχ : (primitiveChars r.val).card ≤ r.val.totient := by
            refine (card_le_univ _).trans_eq ?_
            rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
          refine (sum_le_sum fun χ h => low_defect p hf hq r.property hQ χ h).trans ?_
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
            (hχ.trans ((Nat.totient_le _).trans hQ))).trans ht) (by positivity)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hc (by positivity :
            0 ≤ Z^40*(3*N/Z^198))).trans_eq (by field_simp)
    _ ≤ _ := by
      rw [← sum_mul]
      have h1 := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 1/(q.totient:ℝ))
        hm (by intros; positivity)).trans p.toFrame.harmonic
      exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3*N/Z^118)).trans_eq
        (by field_simp)

def active (N Q : ℕ) : Finset Occurrence :=
  (moduli N).sigma (fun q => q.divisors.attach.filter (fun r => Q < r.val))

def highSet (N Q : ℕ) := (active N Q).image fun x => (separate x).2

theorem active_bound (p : Inputs N Q Z W δ B S) {x : Occurrence} (hx : x ∈ active N Q) :
    (separate x).1 ∈ Icc 1 N ∧ ((separate x).2:ℕ) ≤ N ∧
    Z^40 ≤ ((separate x).2:ℕ) ∧ W^80*(((separate x).2:ℕ):ℝ)^2 ≤ N := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have he := Nat.dvd_of_mem_divisors x.2.property
  have h₃ := Nat.le_of_dvd h₁ he
  refine ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ (separate x).2.pos,
    (Nat.div_le_self _ _).trans h₂⟩,h₃.trans h₂,?_,?_⟩
  · have h := (mem_filter.mp hr).2
    rw [p.hq] at h
    exact le_of_lt (Nat.lt_of_floor_lt h)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr h₃) 2) (by positivity)).trans (p.hR _ hq)

theorem high_total (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, highCost N Q q f) ≤ 5120*N/Z^34 := by
  have hz := p.toFrame.zpos
  let G (z : ℕ × ℕ+) :=
    (∑ χ ∈ primitiveChars (z.2:ℕ), ‖sample N z.1 f z.2 χ‖) / (z.1*(z.2:ℕ)).totient
  have hr : Sharp N Z W (highSet N Q) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (active_bound p hx).2
  have hd : Z^80 ≤ (N:ℝ)^δ :=
    (pow_le_pow_right₀ p.toFrame.zone (by decide : 80 ≤ 500)).trans
      (p.hw.trans ((le_self_pow₀ p.toFrame.wone (by decide : (4:ℕ) ≠ 0)).trans p.hd))
  calc
    _ = ∑ x ∈ active N Q, G (separate x) := by
      rw [active,sum_sigma]
      refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
      unfold G
      rw [separate_mul]
      rfl
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ highSet N Q, G z := by
      apply sum_le_sum_of_injOn separate separate_injective.injOn
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨(active_bound p hx).1,mem_image_of_mem _ hx⟩
      · exact fun _ _ => le_rfl
      · intro z _ _
        unfold G
        positivity
    _ ≤ ∑ h ∈ Icc 1 N, 16 * cap N h Z := by
      rw [sum_product]
      exact sum_le_sum fun h hh => sample_high p.toFrame hr hh hf p.hb hd
    _ ≤ _ := by
      simp only [cap,← mul_sum,← sum_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p.toFrame.harmonic
        (by positivity : 0 ≤ 320*Z^5*N/Z^40)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
      field_simp
      ring

theorem raw_error (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, |residual S f q|) ≤ N/Z^30 := by
  have hp := p.toFrame
  have hz := hp.zpos
  refine (sum_le_sum fun q hq => split_cost p hq f).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (high_total p hf) (low_total p hf)).trans ?_
  have ht : 5123 ≤ Z^4 :=
    (by nlinarith only [hp.hz] : 5123 ≤ Z^2).trans (pow_le_pow_right₀ hp.zone (by decide))
  calc
    _ ≤ 5120*N/Z^34 + 3*N/Z^34 := by
      gcongr
      · exact hp.zone
      · norm_num
    _ = 5123*N/Z^34 := by ring
    _ ≤ Z^4*N/Z^34 := by gcongr
    _ = _ := by field_simp

end SpectralChen.Boxes