import SpectralChen.ShapeBoxGrid

/-!
# Each marked slice is a box of bounded multiplicity
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

variable {i N L k p q m : ℕ} {F : Form} {C : ℝ}

def budget (i : ℕ) (C : ℝ) := ((i:ℝ)+1)*C

theorem budget_ge (i : ℕ) (h : 1 ≤ C) : C ≤ budget i C :=
  le_mul_of_one_le_left (by linarith) (by simp)

theorem card_le (h : m.primeFactorsList.length ≤ i+1) :
    (m.primeFactors.card:ℝ) ≤ (i:ℝ)+1 := by
  have ha := (List.toFinset_card_le (l:=m.primeFactorsList)).trans h
  rw [Nat.toFinset_factors] at ha
  exact_mod_cast ha

theorem sum_bound (hf : Control F (i+1) C) (hN : 2 ≤ N)
    (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p)
    (P : ℕ → Prop) [DecidablePred P] (hr : ∀ p, P p → δ i ≤ len N p)
    (m : ℕ) :
    |∑ p ∈ m.primeFactors, if P p then coeff i N F (x p) (m/p) else 0| ≤ budget i C ∧
    ((∑ p ∈ m.primeFactors, if P p then coeff i N F (x p) (m/p) else 0) ≠ 0 →
      (∀ q : ℕ, q.Prime → q ∣ m → (N:ℝ)^δ i ≤ q) ∧
      (compactRow i N m ∧ ¬m.Prime ∨ Bad i N m)) := by
  have hn := zero_le_one.trans hf.pos
  by_cases he : (∑ p ∈ m.primeFactors, if P p then coeff i N F (x p) (m/p) else 0) = 0
  · rw [he]
    exact ⟨by rw [abs_zero]; exact hn.trans (budget_ge _ hf.pos),fun h => (h rfl).elim⟩
  obtain ⟨p,hp,hc⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hp,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  split at hc
  next ht =>
    obtain ⟨h₁,h₂,h₃⟩ := active_row hN (Nat.pos_of_ne_zero hm) hp hd (hr p ht) (coeff_good hc)
    refine ⟨(abs_sum_le_sum_abs _ _).trans ?_,fun _ => ⟨fun q hq hu =>
      (rough hN hq.pos).mp (h₂ q ((Nat.mem_primeFactorsList hm).mpr ⟨hq,hu⟩)),h₃⟩⟩
    refine (sum_le_sum (g:=fun _ => C) fun t _ => ?_).trans ?_
    · split
      · exact coeff_size hf (hx t) _
      · simpa using hn
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_le h₁) hn
  exact (hc rfl).elim

theorem piece_shape (hN : 2 ≤ N) (hf : Control F (i+1) C) (k L : ℕ) :
    IsBox N (δ i) (budget i C) (piece i N L k F) := by
  have h := sum_bound hf hN (fun _ => value L k) (fun _ => value_nonneg _ _)
    (fun p => p ∈ slice i N L k) (fun _ h => (mem_filter.mp h).2.1)
  refine ⟨fun m _ => (h m).1,fun m _ hm => ((h m).2 hm).1,?_⟩
  by_cases he : (slice i N L k).Nonempty
  · right
    obtain ⟨x,y,hx,hy,hz,hs⟩ := interval hN he
    refine ⟨x,y,coeff i N F (value L k),hx,hy,hz,fun u _ =>
      ⟨(coeff_size hf (value_nonneg _ _) _).trans (budget_ge i hf.pos),
        fun hu => (coeff_good hu).large hN⟩,?_⟩
    intro m hm
    have hm' : m ≠ 0 := by
      intro he
      have := (mem_center.mp hm).2.1
      omega
    rw [piece,← sum_filter,rectangle,hs]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,hm',ne_eq,not_false_eq_true,true_and,and_comm]
  left
  refine ⟨0,0,le_rfl,Nat.zero_le _,fun m _ => ?_⟩
  simp [piece,not_nonempty_iff_eq_empty.mp he,single]

theorem prime_box (hN : 1024 ≤ N) (i : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    IsBox N (δ i) B (single 0 N) := by
  refine ⟨fun m _ => ?_,fun m hm he p hp hd => ?_,
    Or.inl ⟨0,N,Nat.zero_le _,le_rfl,fun _ _ => rfl⟩⟩
  · unfold single
    split
    · rwa [abs_one]
    · rw [abs_zero]; exact zero_le_one.trans hB
  unfold single at he
  split at he
  next h =>
    have ht := (primes_compact (i:=i) hN hm h.2).2.2
    exact (rough (by omega) hp.pos).mp (ht p ((Nat.mem_primeFactorsList h.2.ne_zero).mpr ⟨hp,hd⟩))
  exact (he rfl).elim

end SpectralChen.ShapeBox
