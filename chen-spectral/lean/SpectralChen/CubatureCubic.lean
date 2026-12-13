import SpectralChen.CubatureLinear

/-!
# Integrating the cubic majorants
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace SpectralChen.Endpoint.Upper
open Cubature Shape

theorem atom_mean (i j : ℕ) (h : i+j ≤ 3) :
    Integrable (fun r => atom 3 (coord 2 r) i j) (uniform 2) ∧
    (∫ r, atom 3 (coord 2 r) i j ∂uniform 2) =
      (i.factorial : ℝ) * j.factorial * (3-(i+j)).factorial / 60 := by
  let p : Corner → ℕ := ![i,j,3-(i+j)]
  have he : (fun r => atom 3 (coord 2 r) i j) = monomial (n := 2) p := by
    ext r
    simp [atom,coord,monomial,p,Fin.prod_univ_succ,mul_assoc]
  have hs : (∑ k, p k) = 3 := by simp [p,Fin.sum_univ_succ,← add_assoc,Nat.add_sub_of_le h]
  rw [he,uniform_monomial,hs]
  refine ⟨uniform_monomial_integrable _,?_⟩
  norm_num [p,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem form_mean (q : Form) :
    Integrable (fun r => eval 3 q (coord 2 r)) (uniform 2) ∧
    (∫ r, eval 3 q (coord 2 r) ∂uniform 2) =
      ∑ i ∈ range 4, ∑ j ∈ range (4-i), (q i j : ℝ) *
        ((i.factorial : ℝ) * j.factorial * (3-(i+j)).factorial / 60) := by
  unfold eval sumTri
  norm_num only [show (3:ℕ)+1 = 4 by rfl]
  let F := fun i j r => (q i j : ℝ) * atom 3 (coord 2 r) i j
  have hi (i j : ℕ) (h : i+j ≤ 3) : Integrable (F i j) (uniform 2) :=
    (atom_mean i j h).1.const_mul _
  have hg (i : ℕ) : Integrable (fun r => ∑ j ∈ range (4-i), F i j r) (uniform 2) :=
    integrable_finsetSum _ (fun j hj => hi i j (by have := mem_range.mp hj;omega))
  refine ⟨integrable_finsetSum (range 4) (fun i _ => hg i),?_⟩
  change (∫ r, ∑ i ∈ range 4, ∑ j ∈ range (4-i), F i j r ∂uniform 2) = _
  rw [integral_finsetSum _ (fun i _ => hg i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j hj => hi i j (by have := mem_range.mp hj;omega))]
  refine sum_congr rfl fun j hj => ?_
  unfold F
  rw [integral_const_mul,(atom_mean i j (by have := mem_range.mp hj;omega)).2]

theorem cubic_mean (q : Cubic) :
    Integrable (fun r => eval 3 q.form (coord 2 r)) (uniform 2) ∧
    (∫ r, eval 3 q.form (coord 2 r) ∂uniform 2) = (q.score : ℝ) / 60 := by
  refine ⟨(form_mean _).1,(form_mean _).2.trans ?_⟩
  norm_num [Finset.sum_range_succ,Cubic.form,Cubic.score,Nat.factorial]
  ring

theorem unit_positive {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : 0 < c.X.atPoint l ∧ 0 < c.Y.atPoint l ∧ 0 < c.Z.atPoint l := by
  obtain ⟨hx,hy,hz⟩ := linear_coords c hl
  rw [hx,hy,hz]
  rcases hc.1 with ⟨hs,hx,hy,hz⟩|⟨hs,hx,hy,hz⟩
  · rw [hs]
    push_cast
    exact ⟨add_pos_of_nonneg_of_pos (by exact_mod_cast hx) (by simpa using hp 0),
      add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (by simpa using hp 1),
      add_pos_of_nonneg_of_pos (by exact_mod_cast hz) (by simpa using hp 2)⟩
  · have h₁ : 1 ≤ (c.x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 ≤ (c.y:ℝ) := by exact_mod_cast hy
    have h₃ : 1 ≤ (c.z:ℝ) := by exact_mod_cast hz
    rw [hs]
    push_cast
    exact ⟨by linarith [Dual.bary_sum hl,hp 1,hp 2],by linarith [Dual.bary_sum hl,hp 0,hp 2],
      by linarith [Dual.bary_sum hl,hp 0,hp 1]⟩

theorem row_eval {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    endpointDensity (c.parts l) =
    charge Wave.limitRatio ((c.signal 1).atPoint l) ((c.signal 4).atPoint l) / 10 := by
  have h₁ : Wave.X (c.parts l) Wave.a = (c.signal 1).atPoint l / 10 := by
    simpa only [Int.cast_one,Wave.a] using signal_eq hc hl (t := 1) (by decide) (by decide)
  have h₂ : Wave.X (c.parts l) b₀ = (c.signal 4).atPoint l / 10 := by
    have he := signal_eq hc hl (t := 4) (by decide) (by decide)
    rw [show (↑(4:ℤ):ℝ)/10 = b₀ by norm_num [b₀]] at he
    exact he
  rw [endpointDensity, Wave.A, B₀, h₁,h₂,charge_scale,Real.sq_sqrt Wave.a_pos.le,
    charge_scale,Wave.a]
  ring

theorem row_majorant {c : Cell} {q : Cubic} (hc : c.valid) (ht : test c q)
    {l : Corner → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    0 ≤ eval 3 q.form l / 10000000 ∧
    rowDensity (c.parts l) ≤ ENNReal.ofReal (eval 3 q.form l / 10000000) := by
  obtain ⟨hx,hy,hz⟩ := unit_positive hc hl hp
  obtain ⟨hn,he⟩ := test_bound ht hl hx hy hz
  have hL : ∀ t ∈ c.parts l, 0 < t := by simp [Cell.parts,hx,hy,hz]
  refine ⟨by positivity,?_⟩
  rw [rowDensity,weighted,weighted_eq hL,row_eval hc hl]
  apply ENNReal.ofReal_le_ofReal
  simp only [Cell.parts,List.prod_cons,List.prod_nil,mul_one]
  field_simp
  linarith only [he]

theorem local_upper {c : Cell} {q : Cubic} (hc : c.valid) (ht : test c q) :
    0 ≤ (q.score : ℝ)/60/10000000 ∧
    (∫⁻ r, rowDensity (c.parts (coord 2 r)) ∂uniform 2) ≤
      ENNReal.ofReal ((q.score : ℝ)/60/10000000) := by
  have he : ∀ᵐ r ∂uniform 2, 0 ≤ eval 3 q.form (coord 2 r) / 10000000 ∧
      rowDensity (c.parts (coord 2 r)) ≤ ENNReal.ofReal (eval 3 q.form (coord 2 r) / 10000000) := by
    filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
    exact row_majorant hc ht hr hr'.1
  have hn : 0 ≤ᵐ[uniform 2] (fun r => eval 3 q.form (coord 2 r) / 10000000) :=
    he.mono fun _ hh => hh.1
  rw [← (cubic_mean q).2,← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((cubic_mean q).1.div_const _) hn]
  exact ⟨integral_nonneg_of_ae hn,lintegral_mono_ae (he.mono fun _ hh => hh.2)⟩

end SpectralChen.Endpoint.Upper
