import SpectralChen.Transfer.GlobalResolventEarlierInitial

/-! Preserve the two separate spectral costs at every removed prime.
The principal factor pays for a character of the smaller modulus. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Real Finset DirichletCharacter SpectralChen.Resolvent
open scoped Classical
attribute [local instance] complex_roots

variable {p d N : ℕ} {w : ℕ → ℝ} {M ε : ℝ}

theorem mean_norm {X Y Z : ℂ} {f e e' : ℝ} (hf : 1 ≤ f)
    (he : Z + X = (f:ℂ) * (X-Y)) (hx : ‖X‖ ≤ e) (hz : ‖Z‖ ≤ (f-1)*e') :
    ‖Y‖ ≤ (2*(1-1/f))*((e+e')/2) := by
  have hf' : 0 < f := by linarith only [hf]
  have h : (f:ℂ) * Y = ((f-1:ℝ):ℂ) * X - Z := by
    push_cast
    linear_combination he
  have hu := norm_sub_le (((f-1:ℝ):ℂ) * X) Z
  rw [← h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hf',abs_of_nonneg (sub_nonneg.mpr hf)] at hu
  apply le_of_mul_le_mul_left _ hf'
  have hl : f * (2*(1-1/f)*((e+e')/2)) = (f-1)*(e+e') := by field_simp
  rw [hl]
  linarith only [hu,hz,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hf)]

theorem Band.mix [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    {δ : ℝ} (h' : Band N d w M δ) (hw : Support N (p*d) w) (hc : p.Coprime d) (hN : N.Coprime p)
    (hp : p.Prime) :
    Band N d (off N p w) ((1-g p)*M) (2*(1-g p)*((δ+ε)/2)) := by
  intro χ
  have hf : 1 ≤ (p.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
  have hg : g p = 1/(p.totient:ℝ) := by
    rw [g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hfn : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  rw [hg]
  refine mean_norm hf ?_ (h' χ) (h.nonprincipal hc χ)
  have ht := modes hw hN χ
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ,ite_eq_left hχ]
    push_cast
    field_simp
    linear_combination ht
  · simpa [hχ] using ht


theorem Band.combine [NeZero d] {δ : ℝ} (h : Band N (p*d) w M ε)
    (h' : Band N d w M δ) (hw : Support N (p*d) w)
    (hc : p.Coprime d) (hp : Nat.Prime p) (ho : 3 ≤ p) (he : 0 ≤ δ) (hs : δ ≤ ε) :
    Band N d (if p ∣ N then w else off N p w)
      ((if p ∣ N then 1 else 1-g p)*M) (2*(1-g p)*((δ+ε)/2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases ha : p ∣ N
  · rw [ite_eq_left ha,ite_eq_left ha,one_mul]
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast ho
    have hg : g p ≤ 1/2 := by
      unfold g
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h'.widen ((show δ ≤ (δ+ε)/2 by linarith).trans
      (le_mul_of_one_le_left (by linarith) (by linarith)))
  · rw [ite_eq_right ha,ite_eq_right ha]
    exact h.mix h' hw hc (hp.coprime_iff_not_dvd.mpr ha).symm hp

theorem Band.ladder {I : List ℕ} [NeZero d] {a b : ℝ} (hd : I.Nodup)
    (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ m, m ∣ I.prod → Band N (m*d) w M (a+b*log m))
    (hw : Support N (I.prod*d) w) :
    Band N d (masked N I w) (prob N I * M) (2^I.length * v I * (a+b*log I.prod/2)) := by
  induction I generalizing w M a b with
  | nil =>
    simpa [mask_empty,prob,independent,prefixMask,v] using h 1 (by simp)
  | cons p I ih =>
    obtain ⟨hpn,hi⟩ := List.nodup_cons.mp hd
    obtain ⟨hprime,ho,hp1⟩ := hp p List.mem_cons_self
    have hp' := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hp2 := head_coprime hprime hpn (fun q hq => (hp' q hq).1)
    have hI := list_primes_pos (J:=I) fun q hq => (hp' q hq).1
    rw [List.prod_cons,mul_assoc] at hw
    have hs : Support N (I.prod*d) (if p ∣ N then w else off N p w) := by
      split
      · exact hw.drop
      · exact hw.exclude
    have hlog := log_natCast_nonneg p
    have hgp : 0 ≤ 1-g p := sub_nonneg.mpr (g_pos ho).2.le
    have hw' : ∀ m, m ∣ I.prod →
        Band N (m*d) (if p ∣ N then w else off N p w)
          ((if p ∣ N then 1 else 1-g p)*M)
          (2*(1-g p)*(a+b*log p/2) + 2*(1-g p)*b * log m) := by
      intro m hm
      have mpos := Nat.pos_of_dvd_of_pos hm hI
      have ppos := hprime.pos
      have : NeZero (m*d) := ⟨(Nat.mul_pos mpos (NeZero.pos _)).ne'⟩
      have h₁ := h m (by rw [List.prod_cons]; exact dvd_mul_of_dvd_right hm p)
      have h₂ := h (p*m) (by rw [List.prod_cons]; exact Nat.mul_dvd_mul_left _ hm)
      rw [mul_assoc,Nat.cast_mul,log_mul (by positivity) (by positivity)] at h₂
      have h₃ : Support N (p*(m*d)) w := fun n hn hc =>
        (hw n hn hc).of_dvd_right (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hm (dvd_refl d)))
      have h₄ := h₂.combine h₁ h₃
        (Nat.coprime_mul_iff_right.mpr ⟨hp2.of_dvd_right hm,hp1⟩)
        hprime ho (add_nonneg ha (mul_nonneg hb (log_natCast_nonneg m)))
        (by linarith only [mul_nonneg hb hlog])
      exact h₄.widen (le_of_eq (by ring))
    have hu := ih hi hp' (by positivity) (by positivity) hw' hs
    rw [prob_cons hd,List.length_cons,pow_succ,v,List.prod_cons,Nat.cast_mul,
      log_mul (by have := hprime.pos; positivity) (by positivity)]
    rw [show (if p ∣ N then 1 else 1-g p)*prob N I*M =
        prob N I * ((if p ∣ N then 1 else 1-g p)*M) by ring]
    exact (hu.congr (fun _ hn => mask_rec N p I w hn)).widen (le_of_eq (by ring))

end SpectralChen.Intervals.Rows.Quadratic.Local
#print axioms SpectralChen.Intervals.Rows.Quadratic.Local.Band.ladder
