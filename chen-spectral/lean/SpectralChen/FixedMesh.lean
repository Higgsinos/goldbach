import SpectralChen.FixedParseval
import SpectralChen.Progressions

/-!
# Partitioning divisors in a short band

We divide each dyadic block into K equal parts and use the smallest
actual divisor in each occupied cell as the reference point. This keeps
all endpoints integral and gives a one-sided displacement estimate.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real
open scoped Classical

def cellKey (K d : ℕ) := (Nat.log 2 d, d*K/2^(Nat.log 2 d))
def cells (S : Finset ℕ) (K : ℕ) := S.image (cellKey K)
def cell (S : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) := S.filter (fun d => cellKey K d = i)
def anchor (S : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) :=
  if h : (cell S K i).Nonempty then (cell S K i).min' h else 1

theorem cell_occupied {S : Finset ℕ} {K : ℕ} {i : ℕ × ℕ} (hi : i ∈ cells S K) :
    (cell S K i).Nonempty := by
  obtain ⟨d,hd,he⟩ := mem_image.mp hi
  exact ⟨d,mem_filter.mpr ⟨hd,he⟩⟩

theorem anchor_mem {S : Finset ℕ} {K : ℕ} {i : ℕ × ℕ} (hi : i ∈ cells S K) :
    anchor S K i ∈ cell S K i := by
  rw [anchor, dite_eq_left (cell_occupied hi)]
  exact min'_mem _ _

theorem anchor_le {S : Finset ℕ} {K d : ℕ} {i : ℕ × ℕ} (hd : d ∈ cell S K i) :
    anchor S K i ≤ d := by
  rw [anchor, dite_eq_left (show (cell S K i).Nonempty from ⟨d,hd⟩)]
  exact min'_le _ _ hd

theorem cell_close {K d e : ℕ} (he : 0 < e) (hk : cellKey K d = cellKey K e) :
    d*K ≤ e*(K+1) := by
  obtain ⟨hl,hq⟩ := Prod.mk.inj hk
  rw [hl] at hq
  let t := 2^Nat.log 2 e
  have ht : 0 < t := by unfold t; positivity
  have hl' : t ≤ e := Nat.pow_log_le_self _ he.ne'
  calc
    _ ≤ (d*K/t + 1)*t := (Nat.lt_mul_div_succ _ ht).le.trans_eq (by ring)
    _ = e*K/t*t+t := by unfold t; rw [hq, add_mul, one_mul]
    _ ≤ e*K+e := Nat.add_le_add (Nat.div_mul_le_self _ _) hl'
    _ = _ := by ring

theorem cells_card {N K : ℕ} (hK : 0 < K) {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    (cells S K).card ≤ (Nat.log 2 N + 1) * (2*K) := by
  rw [← card_range (2*K), ← card_range (Nat.log 2 N+1), ← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (b:=2) (mem_Icc.mp (hS hd)).2)), mem_range.mpr ?_⟩
  change d*K/2^(Nat.log 2 d) < 2*K
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ'] at he
  exact (Nat.mul_lt_mul_of_pos_right he hK).trans_eq (by ring)

theorem band_square {b : Band} (hb : b.size ≤ 1/2) {N d : ℕ}
    (hN : 2 ≤ N) (hd : d ∈ b.mods N) : d^2 ≤ N := by
  obtain ⟨⟨hp,_⟩,_,_,hlen⟩ := Band.mem.mp hd
  have hlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from hN))
  have h : log d / log N < 1/2 := hlen.trans_le hb
  have he := (div_lt_iff₀ hlog).mp h
  have hh : log ((d:ℝ)^2) < log N := by rw [log_pow]; push_cast; linarith
  exact_mod_cast ((log_lt_log_iff (by positivity) (by positivity)).mp hh).le

def inMiddle (N x : ℕ) := N ≤ 4*x ∧ 4*x ≤ 3*N

def edges (N K : ℕ) :=
  Icc (N/4) (N/4+3*N/K+1) ∪ Icc (3*N/4) (3*N/4+3*N/K+1)

theorem edges_card (N K : ℕ) : (edges N K).card ≤ 2*(3*N/K+2) := by
  unfold edges
  refine (card_union_le _ _).trans ?_
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

theorem drift {x p N K : ℕ} (hK : 4 ≤ K) (hu : 4*p ≤ 3*N)
    (hc : x*K ≤ p*(K+1)) : 4*x ≤ 4*p+3*N/K := by
  have h₁ : (4*x-4*p)*K ≤ 3*N := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
  have h₂ := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr h₁
  omega

theorem moved_inside {x p N K : ℕ} (hK : 4 ≤ K) (hN : 0 < N)
    (hu : 4*p ≤ 3*N) (hc : x*K ≤ p*(K+1)) : x < N := by
  have h := drift hK hu hc
  have ht : 3*N/K < N := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by nlinarith)
  omega

theorem away_edges {x p N K : ℕ} (hK : 4 ≤ K) (hp : p ≤ x)
    (hc : x*K ≤ p*(K+1)) (he : x ∉ edges N K) :
    inMiddle N x ↔ inMiddle N p := by
  simp only [edges, mem_union, mem_Icc] at he
  unfold inMiddle
  by_cases hu : 4*p ≤ 3*N
  · have h := drift hK hu hc
    omega
  · omega

end SpectralChen.LargeSieve