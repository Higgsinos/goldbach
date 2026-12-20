import Second.Frames.MiddleNormalize
import Second.Frames.ExpNegative
import Second.Frames.CompactEuler

/-! The ordinary product of the smallest available primes minimizes the
product at fixed cardinality. Their inverse-density product maximizes
the divisor loss. Both comparisons are elementary finite products. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem card_sdiff_order {P R : Finset ℕ} (h : P.card≤R.card) : (P\R).card≤(R\P).card := by
  rw [card_sdiff,card_sdiff,inter_comm P R]
  omega

theorem product_compare_threshold {P R : Finset ℕ} (t : ℕ) (ht : 1≤t) (hcard : R.card≤P.card)
    (hsmall : ∀ p∈R\P,p≤t) (hlarge : ∀ p∈P\R,t≤p) :
    (∏ p∈R,p)≤∏ p∈P,p := by
  let S:=R\P
  let T:=P\R
  have hc : S.card≤T.card := card_sdiff_order hcard
  have h1 : (∏ p∈S,(p:ℝ))≤(t:ℝ)^S.card := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) (fun p hp=>by exact_mod_cast hsmall p hp)
  have h2 : (t:ℝ)^T.card≤∏ p∈T,(p:ℝ) := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) (fun p hp=>by exact_mod_cast hlarge p hp)
  have h3 :=pow_le_pow_right₀ (by exact_mod_cast ht : (1:ℝ)≤t) hc
  have h := h1.trans (h3.trans h2)
  have heR : (R∩P)∪S=R := by ext p; simp [S] <;> tauto
  have heP : (R∩P)∪T=P := by ext p; simp [T] <;> tauto
  have hdisR : Disjoint (R∩P) S := disjoint_left.mpr (by intro p hp hS; exact (mem_sdiff.mp hS).2 (by have h:=mem_inter.mp hp; first | exact h.1 | exact h.2))
  have hdisP : Disjoint (R∩P) T := disjoint_left.mpr (by intro p hp hT; exact (mem_sdiff.mp hT).2 (by have h:=mem_inter.mp hp; first | exact h.1 | exact h.2))
  have hh :=mul_le_mul_of_nonneg_left h (prod_nonneg (s:=R∩P) (fun p _=>Nat.cast_nonneg (α:=ℝ) p))
  rw [←prod_union hdisR,←prod_union hdisP,heR,heP,←Nat.cast_prod,←Nat.cast_prod] at hh
  exact_mod_cast hh

def lossLocal (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)

theorem lossLocal_ge_one {p : ℕ} (hp : 3≤p) : 1≤lossLocal p := by
  have hh : (3:ℝ)≤p := by exact_mod_cast hp
  unfold lossLocal
  exact (one_le_div (by linarith)).mpr (by linarith)

theorem lossLocal_antitone {p q : ℕ} (hp : 3≤p) (hpq : p≤q) : lossLocal q≤lossLocal p := by
  have hh : (3:ℝ)≤p := by exact_mod_cast hp
  have hq : (p:ℝ)≤q := by exact_mod_cast hpq
  unfold lossLocal
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hq]

theorem loss_compare_threshold {P R : Finset ℕ} (t : ℕ) (ht : 3≤t) (hcard : P.card≤R.card)
    (hP : ∀ p∈P,3≤p) (hR : ∀ p∈R,3≤p)
    (hsmall : ∀ p∈R\P,p≤t) (hlarge : ∀ p∈P\R,t≤p) :
    (∏ p∈P,lossLocal p)≤∏ p∈R,lossLocal p := by
  let S:=P\R
  let T:=R\P
  have hc : S.card≤T.card := card_sdiff_order hcard
  have h1 : (∏ p∈S,lossLocal p)≤lossLocal t^S.card := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun p hp=>(lossLocal_ge_one (hP p (mem_sdiff.mp hp).1)).trans' zero_le_one)
      (fun p hp=>lossLocal_antitone ht (hlarge p hp))
  have h2 : lossLocal t^T.card≤∏ p∈T,lossLocal p := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _=>(lossLocal_ge_one ht).trans' zero_le_one)
      (fun p hp=>lossLocal_antitone (hR p (mem_sdiff.mp hp).1) (hsmall p hp))
  have h :=h1.trans ((pow_le_pow_right₀ (lossLocal_ge_one ht) hc).trans h2)
  have heR : (R∩P)∪T=R := by ext p; simp [T] <;> tauto
  have heP : (R∩P)∪S=P := by ext p; simp [S] <;> tauto
  have hdisR : Disjoint (R∩P) T := disjoint_left.mpr (by intro p hp hT; exact (mem_sdiff.mp hT).2 (by have h:=mem_inter.mp hp; first | exact h.1 | exact h.2))
  have hdisP : Disjoint (R∩P) S := disjoint_left.mpr (by intro p hp hS; exact (mem_sdiff.mp hS).2 (by have h:=mem_inter.mp hp; first | exact h.1 | exact h.2))
  have hh :=mul_le_mul_of_nonneg_left h (prod_nonneg (s:=R∩P) (fun p hp=>(lossLocal_ge_one (hR p (mem_inter.mp hp).1)).trans' zero_le_one))
  rwa [←prod_union hdisP,←prod_union hdisR,heP,heR] at hh

def divisorCut (omit7 : Bool) (t : ℕ) := (compactPrimes.filter (fun p=>p≤t)).filter (fun p=>omit7=true→p≠7)

theorem divisorCut_bound {P : Finset ℕ} {omit7 : Bool} (hP : ∀ p∈P,p.Prime ∧ 5<p ∧ (omit7=true→p≠7))
    {t : ℕ} (ht : t<300) {p : ℕ} (hp : p∈P) (h : p∉divisorCut omit7 t) : t<p := by
  by_contra! hle
  obtain ⟨hpr,h5,h7⟩:=hP p hp
  exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨compact_coverage (by have h6 : p≠6:=fun h=> (by decide : ¬Nat.Prime 6) (h ▸ hpr); omega) (hle.trans_lt ht) hpr,hle⟩,h7⟩)

theorem divisorLoss_budget {N a b t t' : ℕ} {omit7 : Bool} (hN : 0<N) (heven : 2∣N)
    (h7 : omit7=true→¬7∣N) (hb : 0<b) (hlog : log (N:ℝ)≤(a:ℝ)/b)
    (ht : 3≤t) (ht' : t'<300) (hnext : t≤t')
    (hcards : (divisorCut omit7 t').card=(divisorCut omit7 t).card+1)
    (hprod : SpectralChen.Resolvent.Finite.prec < (2*∏ p∈divisorCut omit7 t',p)*negLower a b) :
    divisorLoss N≤∏ p∈divisorCut omit7 t,lossLocal p := by
  let P:=middleDivisors N
  let R:=divisorCut omit7 t
  let R':=divisorCut omit7 t'
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ 5<p ∧ (omit7=true→p≠7) := by
    obtain ⟨hpr,h5⟩:=middleDivisors_prime hp
    exact ⟨hpr,h5,fun h he=>h7 h (he ▸ middleDivisors_dvd hp)⟩
  have hprodN : (2*∏ p∈P,p)∣N := by
    have hs : insert 2 P⊆N.primeFactors := by
      intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,heven,hN.ne'⟩
      · exact (mem_filter.mp hp).1
    have hnot : 2∉P := by intro h; have h':= (hP 2 h).2.1; omega
    rw [←show (∏ p∈insert 2 P,p)=2*∏ p∈P,p from prod_insert hnot]
    exact (prod_dvd_prod_of_subset _ _ _ hs).trans (N.prod_primeFactors_dvd)
  have hcard : P.card≤R.card := by
    by_contra! h
    change R'.card=R.card+1 at hcards
    have hc : R'.card≤P.card := by omega
    have hsmall : ∀ p∈R'\P,p≤t' := fun p hp=>(mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2
    have hlarge : ∀ p∈P\R',t'≤p := fun p hp=>(divisorCut_bound hP ht' (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2).le
    have hprod' :=product_compare_threshold t' (by omega) hc hsmall hlarge
    have hlt:=exp_lt_integer hb hprod
    have hnle : (N:ℝ)≤exp ((a:ℝ)/b) := (log_le_iff_le_exp (by exact_mod_cast hN : (0:ℝ)<N)).mp hlog
    have hbound :=Nat.le_of_dvd hN hprodN
    have hh : (2*∏ p∈R',p)≤N := (Nat.mul_le_mul_left 2 hprod').trans hbound
    exact (not_lt_of_ge (by exact_mod_cast hh : ((2*∏ p∈R',p:ℕ):ℝ)≤N)) (hnle.trans_lt hlt)
  unfold divisorLoss
  apply loss_compare_threshold t ht hcard (fun p hp=>by have h:=(hP p hp).2.1; omega)
  · intro p hp
    exact (compact_coords (mem_filter.mp (mem_filter.mp hp).1).1).1 |>.trans' (by decide)
  · intro p hp; exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2
  · intro p hp
    exact (divisorCut_bound hP (hnext.trans_lt ht') (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2).le

end
end Second.Frames

