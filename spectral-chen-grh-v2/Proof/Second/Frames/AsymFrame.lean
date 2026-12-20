import Second.Frames.MatrixSource

/-! An ordered rectangle with independent first and second long windows.
The same polynomial Mellin kernel is used by both physical triple measures. -/

open scoped BigOperators Classical
open Finset Real

namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

structure AsymFrame where
  kernel : Cell
  short : Finset ℕ
  long₁ : Finset ℕ
  long₂ : Finset ℕ
  g₁ : ℕ → ℝ
  g₂ : ℕ → ℝ
  a : ℝ

namespace AsymFrame

def sample (f : AsymFrame) : Finset Triple :=
  f.short ×ˢ (f.long₁ ×ˢ f.long₂)

def density (f : AsymFrame) (N : ℕ) (i : Triple) : ℝ :=
  f.a * f.kernel.b * f.g₁ i.2.1 * f.g₂ i.2.2 * f.kernel.W ((prod i:ℝ)/N)

def nonnegative (f : AsymFrame) : Prop :=
  0 ≤ f.a ∧ (∀ r ∈ f.long₁, 0 ≤ f.g₁ r) ∧ (∀ r ∈ f.long₂, 0 ≤ f.g₂ r)

def primes (f : AsymFrame) : Prop :=
  (∀ q ∈ f.short, q.Prime) ∧ (∀ r ∈ f.long₁, r.Prime) ∧ (∀ r ∈ f.long₂, r.Prime)

theorem density_nonneg (f : AsymFrame) (N : ℕ) (hf : f.nonnegative)
    {i : Triple} (hi : i ∈ f.sample) : 0 ≤ f.density N i := by
  obtain ⟨hq,hr,hs⟩ := by
    obtain ⟨hq,hr⟩ := mem_product.mp hi
    exact show i.1 ∈ f.short ∧ i.2.1 ∈ f.long₁ ∧ i.2.2 ∈ f.long₂ from
      ⟨hq,(mem_product.mp hr).1,(mem_product.mp hr).2⟩
  have hb := f.kernel.bpos
  unfold density
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hf.1 hb.le) (hf.2.1 _ hr))
    (hf.2.2 _ hs)) (f.kernel.W_bounds _).1

theorem density_zero (f : AsymFrame) {N : ℕ} (hN : 0 < N) {i : Triple}
    (hi : N ≤ prod i) : f.density N i = 0 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have h : 1 ≤ ((prod i:ℕ):ℝ)/N := (one_le_div hN').mpr (by exact_mod_cast hi)
  have hw : w (↑(prod i)/(N:ℝ)) = 0 := by
    unfold w
    split
    · rename_i hh
      rw [le_antisymm hh.2 h]
      norm_num
    · rfl
  simp [density, W, hw]

theorem sample_prod_pos (f : AsymFrame) (hf : f.primes)
    {i : Triple} (hi : i ∈ f.sample) : 0 < prod i := by
  obtain ⟨hq,hrhs⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp hrhs
  exact Nat.mul_pos (Nat.mul_pos (hf.1 _ hq).pos (hf.2.1 _ hr).pos) (hf.2.2 _ hs).pos

def shortLong (c : Cell) (N : ℕ) : AsymFrame :=
  ⟨c,c.short N,c.long,c.long,(fun r => c.G (log r)),(fun r => c.G (log r)),1/4⟩

theorem shortLong_sample (c : Cell) (N : ℕ) : (shortLong c N).sample = c.sample N := rfl

theorem shortLong_density (c : Cell) (N : ℕ) (i : Triple) :
    (shortLong c N).density N i = c.density N i := by
  unfold density shortLong Cell.density
  ring

def primeMass (f : AsymFrame) (N : ℕ) : ℝ :=
  ∑ i ∈ f.sample, if (N-prod i).Prime then f.density N i else 0

end AsymFrame
end
end Second.Frames
