import Second.Flow.PackedSlot
import Second.Flow.PackedPrefix

namespace Second.Flow.Compact

open Finset Real
open scoped Classical
noncomputable section

structure SlotData where
  j : ℕ
  mass : ℕ
  terminal : Bool
  deriving DecidableEq

def replay (n K k : ℕ) (P : BlockGrid) : List SlotData → Bool × BlockGrid
  | [] => (P.ok n,P)
  | v::vs =>
    let r := packedSlot n K k P v.j v.mass v.terminal
    let tail := replay n K k r.2 vs
    (r.1 && tail.1,tail.2)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure SlotSpec (r : ι→ℝ) (K : ℕ) (v : SlotData) (w : ι→ℝ) : Prop where
  jpos : 0 < v.j
  nonneg : ∀ p,0 ≤ w p
  shift : ∀ p,0 < w p→log (r p+2) ≤ (v.j:ℝ)/K
  mass : (∑ p,w p*(r p)⁻¹) ≤ (v.mass:ℝ)/S
  weighted : v.j ≤ 13*K → v.terminal=false →
      (∑ p,w p*(r p)⁻¹*(r p+1)) ≤ (∑ l ∈ Ioc (max 153 ((v.j-1)*(32/K))) (v.j*(32/K)), Atoms.table l:ℕ)/(10^14:ℝ)

def finalAmplitude (a : ι→ℝ) (V : List SlotData) (w : SlotData→ι→ℝ) : ι→ℝ :=
  fun p => a p+(V.map (fun v => w v p)).sum

lemma finalAmplitude_cons (a : ι→ℝ) (v : SlotData) (V : List SlotData) (w : SlotData→ι→ℝ) :
    finalAmplitude a (v::V) w = finalAmplitude (fun p=>a p+w v p) V w := by
  funext p
  simp [finalAmplitude,add_assoc]

lemma remaining_amplitude_nonneg (r : ι→ℝ) (K : ℕ) (V : List SlotData) (w : SlotData→ι→ℝ)
    (h : ∀ v∈V,SlotSpec r K v (w v)) (p : ι) :
    0 ≤ (V.map (fun v=>w v p)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact (h v hv).nonneg p

theorem replay_valid (P : BlockGrid) (n H K k : ℕ) (r : ι→ℝ) (hr : ∀ p,1 ≤ r p)
    (symbol : Bool) (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (a : ι→ℝ) (V : List SlotData) (w : SlotData→ι→ℝ)
    (hK : 0 < K) (hk : 0 < k) (ha : ∀ p,0 ≤ a p) (hfinal : ∀ p,finalAmplitude a V w p ≤ 1)
    (h : ∀ v∈V,SlotSpec r K v (w v)) (hcheck : (replay n K k P V).1=true)
    (hold : P.Valid n r H (50/193) (601/1000) 10000000 (compactC r symbol) a k) :
    (replay n K k P V).2.Valid n r H (50/193) (601/1000) 10000000 (compactC r symbol) (finalAmplitude a V w) k := by
  induction V generalizing a P with
  | nil =>
    have he : finalAmplitude a [] w=a := by funext p; simp [finalAmplitude]
    rw [he]
    exact hold
  | cons v V ih =>
    have hv' := h v (List.mem_cons_self)
    have hrest : ∀ u∈V,SlotSpec r K u (w u) := fun u hu=>h u (List.mem_cons_of_mem _ hu)
    have ha1 : ∀ p,a p+w v p ≤ 1 := by
      intro p
      have hr0 := remaining_amplitude_nonneg r K V w hrest p
      have htot := hfinal p
      simp [finalAmplitude] at htot
      linarith
    have hnonneg : ∀ p,0 ≤ a p+w v p := fun p=>add_nonneg (ha p) (hv'.nonneg p)
    simp only [replay,Bool.and_eq_true] at hcheck
    have hnext := packedSlot_valid P n r hr symbol hv hcard H a (w v) K k v.j v.mass v.terminal
      hK hk hv'.jpos ha hv'.nonneg ha1 hv'.shift hv'.mass hv'.weighted hcheck.1 hold
    rw [finalAmplitude_cons] at hfinal ⊢
    exact ih _ _ hnonneg hfinal hrest hcheck.2 hnext

lemma replay_fit (P : BlockGrid) (n K k : ℕ) (V : List SlotData)
    (hcheck : (replay n K k P V).1=true) :
    (replay n K k P V).2.fit n := by
  induction V generalizing P with
  | nil => exact BlockGrid.fit_of_ok hcheck
  | cons v V ih =>
    simp only [replay,Bool.and_eq_true] at hcheck
    exact ih _ hcheck.2

end
end Second.Flow.Compact
