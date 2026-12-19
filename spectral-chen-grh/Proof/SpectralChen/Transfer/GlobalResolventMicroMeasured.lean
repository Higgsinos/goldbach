import SpectralChen.Transfer.GlobalResolventMicroCost
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Finset SignedStep
open SpectralChen.Intervals SmoothingLimit Rows.Ordered
open Middle (other other_coprime mask_split)

structure Prices (R : Tariff) (c : Cell) (N : ℕ) (P : List ℕ) (C : ℝ) : Prop where
  nonneg : R.Nonneg
  large : 21 ≤ log N
  height : c.b ≤ R.H
  range : ∀ p ∈ P, (p:ℝ) ≤ c.z
  short : Fourier.mass (c.short N) ≤ R.S
  long : ∀ d : ℕ, c.T5 d R.J R.B
  spacing : Fourier.spacing (c.short N) c.Q ≤ R.W*exp (c.b-2*c.Y)
  three : 3 ≤ c.z
  even : 3 ∣ N → 2 ≤ C

def scaled (R : Tariff) (c : Cell) (N : ℕ) (u C : ℝ) (i d : ℕ) :=
  C * R.kernel c N u i d

theorem scale_cost {F : ℕ → ℝ} {C : ℝ} (hf : ModulusCost F) (hc : 0 ≤ C) :
    ModulusCost (fun d => C*F d) := by
  refine ⟨fun d => mul_nonneg hc (hf.pos d),
    fun p d hp => mul_le_mul_of_nonneg_left (hf.down p d hp) hc,?_⟩
  intro p d hp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.up p d hp) hc

namespace Input
variable {R : Tariff} {c : Cell} {N : ℕ} {P I J A K L X : List ℕ} {u C M : ℝ}
    (h : Input c N P C M) (r : Prices R c N P C)
include h r

theorem direct (hl : (L++X).Nodup) (hs : L++X ⊆ P)
    {a : ℕ} (hc : a.Coprime (L.prod*X.prod)) (hx : log X.prod ≤ u) :
    |c.L N (Cell.residue a (L.prod*X.prod)) - c.L N (Cell.reference (L.prod*X.prod))| /
      ((N:ℝ)/6) ≤ R.kernel c N u L.prod X.prod := by
  have hp := fun p hm => (h.primes p (hs hm)).1
  have hdiv : L.prod*X.prod ∣ Cell.P c.z := by
    have e : (L ++ X).prod = ∏ p ∈ (L++X).toFinset, p := by
      generalize L ++ X = Y at *
      clear * - hl
      induction Y with
      | nil => simp
      | cons p Y ih =>
        obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using hn),ih hd]
    rw [← List.prod_append,e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hs (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  exact r.nonneg.T9 h.positive h.cutoff h.support hdiv hc (r.long _) r.short r.height
    (list_primes_pos fun p hm => hp p (List.mem_append_left _ hm))
    (list_primes_pos fun p hm => hp p (List.mem_append_right _ hm)) hx r.spacing

theorem measured (he : P = J ++ (I ++ K)) (ha : A.Sublist J)
    (hu : log A.prod ≤ u) (hk : K = [] ∨ K = [3])
    (hl : L.Nodup) (hL : L ⊆ I) (hx : X.Nodup) (hX : X ⊆ A)
    (hact : ∀ p ∈ L ++ X, ¬p ∣ N) :
    |restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K) (bits N (L++X))| ≤
      scaled R c N u C (L.prod*K.prod) X.prod := by
  have hs : (A ++ I ++ K).Sublist P := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hsub : L++X ⊆ A++I := by
    intro p hm
    rcases List.mem_append.mp hm with hm|hm
    · exact List.mem_append_right _ (hL hm)
    exact List.mem_append_left _ (hX hm)
  have hsub' : L++X ⊆ P := fun _ hm => hs.subset (List.mem_append_left _ (hsub hm))
  have hp := fun p hm => (h.primes p (hsub' hm)).1
  have hpos := list_primes_pos (J:=L) fun p hm => hp p (List.mem_append_left _ hm)
  have hnd := h.nodup.sublist hs
  have hd : (L++X).Nodup := by
    refine List.nodup_append.mpr ⟨hl,hx,?_⟩
    intro p hm q hq heq
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 q (hX hq) p (hL hm) heq.symm
  have hc : N.Coprime (L++X).prod := list_coprime fun p hm =>
    ((hp p hm).coprime_iff_not_dvd.mpr (hact p hm)).symm
  have hxu : log X.prod ≤ u := by
    obtain ⟨Y,hy,hs'⟩ := List.subperm_iff.mp (List.subperm_of_subset hx hX)
    have hdiv : X.prod ∣ A.prod := by rw [←hy.prod_eq]; exact hs'.prod_dvd_prod
    have ha' := list_primes_pos (J:=A) fun p hm =>
      (h.primes p (hs.subset (List.mem_append_left _ (List.mem_append_left _ hm)))).1
    have hx' := list_primes_pos (J:=X) fun p hm => hp p (List.mem_append_right _ hm)
    exact (log_le_log (Nat.cast_pos.mpr hx') (Nat.cast_le.mpr (Nat.le_of_dvd ha' hdiv))).trans hu
  have h₀ : |(reflection c N - reflectedRef c N P) (bits N (L++X))| ≤
      R.kernel c N u L.prod X.prod := by
    rw [reflected_trace h.nodup hd hsub' hp hact,abs_div,
      abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6),List.prod_append]
    exact h.direct r hd hsub' (by rwa [List.prod_append] at hc) hxu
  have hu' := (log_natCast_nonneg _).trans hu
  have hnn := r.nonneg.cost c N (L.prod*K.prod) hu'
  rw [scaled]
  rcases hk with rfl|rfl
  · simp only [List.prod_nil,mul_one,restrictBy_apply,prefixMask,one_mul]
    exact h₀.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h₀) h.scale)
  by_cases h3 : 3 ∣ N
  · simp only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul,
      List.prod_cons,List.prod_nil,mul_one]
    exact h₀.trans ((r.nonneg.triple c N X.prod hu' hpos).trans (mul_le_mul_of_nonneg_right
      (r.even h3) ((r.nonneg.cost c N _ hu').pos _)))
  have h3' : 3 ∉ L++X :=
    fun hm => (List.nodup_append.mp hnd).2.2 3 (hsub hm) 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three h3' hp
  have hs' : 3::(L++X) ⊆ P := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · exact hs.subset (by simp)
    exact hsub' hL
  have hd' := List.nodup_cons.mpr ⟨h3',hd⟩
  have hot : ∀ p ∈ 3::(L++X), ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact hact p hm
  rw [three_trace r.three h.support h.nodup hd' hs' (fun p hm => (h.primes p (hs' hm)).1) hot,
    abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  apply le_trans _ (le_mul_of_one_le_left (hnn.pos X.prod) h.scale)
  have ht := h.direct r (L:=3::L) (X:=X) hd' hs' (a:=other N (L++X).prod)
    (by rw [List.prod_cons,mul_assoc,←List.prod_append]; exact other_coprime h3 hc3 hc) hxu
  rw [List.prod_cons,mul_assoc,←List.prod_append] at ht
  simpa only [List.prod_cons,List.prod_nil,mul_one,mul_comm L.prod 3] using ht

end Input
end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Input.measured
