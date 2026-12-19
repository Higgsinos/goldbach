import Chen.Intervals.S678.S678Read
import SpectralChen.Prime.GlobalEarlierSquare
import Chen.Estimates.Middle.ReciprocalSmallEarlyReflect

/-! The ordinary-side part of a row budget. The negative half mass in
the earlier group is kept on the left until both costs are added. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos debit)
open SignedReflection.Targets (GRH)
open S09 (Row)
open Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def cost (h : Bool) (r : Row) (z : OpeningGroup) (t : Quote) : ℝ :=
  units (marked z r (root h z r)) / 2 +
  (1+val (plus z r (root h z r) (if h then r.upper z else r.upper z-160))) *
    ((if h then 0.18 else 0.23)*norm t.e) +
  (1+val (plus z r (root h z r) (r.upper z+96)))*(0.16*norm t.g) +
  1.5*((r.hi:ℝ)/128)/norm t.v*(0.1*norm t.f)

variable {r : Row} {t : Quote} {z : OpeningGroup} {N : ℕ}

theorem earlier_geography (hr : r ∈ S67.rows) :
    r.iy = (r.iy/8)*8 ∧ 2496 ≤ r.iy := by
  have he : S67.rows.all (fun s => decide (s.iy = (s.iy/8)*8 ∧ 2496 ≤ s.iy)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp he r hr)

theorem mid_ordinary (G : GRH) (p : Notes true r z t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    debit .first N (exp (r.iz/128)) (exp (r.iy/128)) ≤
      B .first N (exp (r.iz/128)) * (cost true r z t + 0.0000001) := by
  obtain ⟨hi,hy,_,_,hg,hf,_⟩ := middle_ok p
  have h₀ := B_pos hn .first (exp (r.iz/128))
  have hh := p.reading G hn he ha hb
  have hX := p.total G hn he ha hb
  have hh' := le_trans (le_add_of_nonneg_right (mul_nonneg h₀.le
    (Middle.rebate_nonneg N (r.iz/128) (r.iy/128)))) hX
  have hy' : 11 ≤ (r.iy:ℝ)/128/2 := by
    have he : (2816:ℝ) ≤ r.iy := by exact_mod_cast hy
    linarith
  have hu := (view_valid z.n (by norm_num : (0:ℝ) ≤ 1.0005)
    (root true z r) (r.k z-r.upper z)).1
  change 0 ≤ (profile true z r (r.k z-r.upper z)).1 at hu
  have h := hh.geo.ordinary G (by omega : 200 ≤ r.iz/4) p.toPlace.Z_eq hb
    (norm_pos p.pos) (p.rate G) hy' hu hh' hh.square
  rw [p.level] at h hu
  have he₀ := p.toPlace.costExp
  have hf₀ : exp (-((r.iy:ℝ)/128/2)) ≤ norm t.f := by
    rw [show (r.iy:ℝ)/128/2 = r.iy/256 by ring]
    simpa using norm_exp (by decide : 0 < 256) hf
  have hv := norm_pos p.pos
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₀
    (by norm_num : (0:ℝ) ≤ 0.18)) (add_nonneg zero_le_one hu)
  have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf₀
    (by norm_num : (0:ℝ) ≤ 0.1)) (show 0 ≤ 1.5*((r.hi:ℝ)/128)/norm t.v by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ h₀.le
  simp only [cost,ite_true,hg,show norm 0 = 0 by simp [norm],mul_zero,add_zero]
  linarith only [ht,ht']

theorem early_ordinary (G : GRH) (hr : r ∈ S67.rows) (p : Notes false r z t)
    (hn : 4 ≤ N) (he : Even N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    debit .first N (exp (r.iz/128)) (exp (r.iy/128)) +
      B .first N (exp (r.iz/128)) * (Middle.rebate N (r.iz/128) (r.iy/128)/2) ≤
      B .first N (exp (r.iz/128)) * (cost false r z t + 0.0000001) := by
  obtain ⟨_,_,_,hl,hk,hz,hu,h640,hf,hg,_⟩ := earlier_ok p
  have h₀ := B_pos hn .first (exp (r.iz/128))
  have hh := p.reading G hn he ha hb
  have hX := p.total G hn he ha hb
  obtain ⟨hm,hy⟩ := earlier_geography hr
  let a : ℝ := (r.iy:ℝ)/256-2.5
  let b : ℝ := (r.iy:ℝ)/256+1.5
  have haq : a = (↑((r.iy-640)/8:ℕ):ℝ)/32 := by
    have h : ((r.iy-640)/8)*8 + 640 = r.iy := by omega
    have h' : (↑((r.iy-640)/8:ℕ):ℝ)*8 + 640 = r.iy := by exact_mod_cast h
    unfold a
    linarith only [h']
  have hα : (↑(r.upper z - 160:ℕ):ℝ)/z.K/2 = a := by
    rw [Nat.cast_sub hl,sub_div,hh.cutoff,p.grid]
    unfold a
    norm_num
    ring
  have hβ : (↑(r.upper z + 96:ℕ):ℝ)/z.K/2 = b := by
    rw [Nat.cast_add,add_div,hh.cutoff,p.grid]
    unfold b
    norm_num
    ring
  have h1 := fun q => hh.square_at q (show r.upper z-160 ≤ r.k z by omega)
  have h2 := fun q => hh.square_at q hk
  rw [hα,p.level] at h1
  rw [hβ,p.level] at h2
  have hzr : (r.iz:ℝ)/128 ≤ a := by
    have hh' : 2*(r.iz:ℝ)+640 ≤ r.iy := by exact_mod_cast hz
    unfold a
    linarith
  have hy' : (2496:ℝ) ≤ r.iy := by exact_mod_cast hy
  have hv := norm_pos p.pos
  have hA := val_nonneg (plus z r (root false z r) (r.upper z-160))
  have hB := val_nonneg (plus z r (root false z r) (r.upper z+96))
  have h := hh.geo.lower_book G (show 156 ≤ r.iz/4 by have := p.zmin; omega)
    p.toPlace.Z_eq (show 232 ≤ (r.iy-640)/8 by omega) haq hb hv (p.rate G)
    hzr (show a ≤ b by unfold a b;linarith) (by unfold b;linarith)
    (by unfold b;linarith) hA hB hX h1 h2
  have he₀ := p.toPlace.costExp
  have hf₀ : exp (-b) ≤ norm t.f := by
    have h' := norm_exp (by decide : 0 < 256) hf
    rw [show b = (↑(r.iy+384:ℕ):ℝ)/↑(256:ℕ) by unfold b;push_cast;ring]
    exact h'
  have hg₀ : exp (-a) ≤ norm t.g := by
    rw [show a = (↑(r.iy-640:ℕ):ℝ)/↑(256:ℕ) by
      unfold a;rw [Nat.cast_sub h640];push_cast;ring]
    exact norm_exp (by decide : 0 < 256) hg
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₀
    (by norm_num : (0:ℝ) ≤ 0.23)) (add_nonneg zero_le_one hA)
  have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf₀
    (by norm_num : (0:ℝ) ≤ 0.1)) (show 0 ≤ 1.5*((r.hi:ℝ)/128)/norm t.v by positivity)
  have ht'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg₀
    (by norm_num : (0:ℝ) ≤ 0.16)) (add_nonneg zero_le_one hB)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ h₀.le
  simp only [cost,Bool.false_eq_true,ite_false]
  linarith only [ht,ht',ht'']

#print axioms mid_ordinary
#print axioms early_ordinary
end SignedReflection.Reciprocal.Lower
