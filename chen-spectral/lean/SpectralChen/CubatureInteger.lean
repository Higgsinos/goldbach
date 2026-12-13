import SpectralChen.CubatureTree

/-!
# Scaling the tetrahedral data to real coordinates

An integer plane represents a strict open half-space. Testing the
vertices weakly and the center strictly suffices throughout the interior.
-/

namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

noncomputable section

theorem Dpos : (0:ℝ) < D := by norm_num [D]
theorem Spos : (0:ℝ) < scale := by norm_num [scale]
theorem decomp : (10:ℤ) * lo = D := by decide
theorem lo_eq : (lo:ℝ) / D = a := by norm_num [lo,D,a]
theorem hi_eq : (hi:ℝ) / D = b₀ := by norm_num [hi,D,b₀]

def P.real (p : P) : Triple := (p.x / (D:ℝ),p.y / (D:ℝ),p.z / (D:ℝ))

def T.atV (v : T) : Vert → P := ![v.a,v.b,v.c,v.d]
def T.real (v : T) (i : Vert) := (v.atV i).real

theorem T.at_all (v : T) (f : P → Bool) (h : v.all f = true) (i : Vert) :
    f (v.atV i) = true := by
  simp only [T.all,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem T.sum_eq (v : T) (f : P → ℤ) :
    (v.sum f : ℝ) = ∑ i, (f (v.atV i) : ℝ) := by
  simp [T.sum,T.atV,Fin.sum_univ_succ,add_assoc]

def Plane.real (f : Plane) (p : Triple) :=
  f.x * (p.1 * D) + f.y * (p.2.1 * D) + f.z * (p.2.2 * D) + f.d

theorem Plane.real_eval (f : Plane) (p : P) :
    f.real p.real = f.eval p := by
  simp only [Plane.real,P.real,div_mul_cancel₀ _ Dpos.ne',Plane.eval]
  push_cast
  rfl

theorem Plane.neg_eq (f : Plane) (p : Triple) : f.neg.real p = - f.real p := by
  simp only [Plane.neg,Plane.real,Int.cast_neg]
  ring

theorem Plane.linear (f : Plane) (v : Vert → Triple) : linearOn v f.real := by
  have hx : linearOn v (fun p => p.1) := fun _ _ => rfl
  have hy : linearOn v (fun p => p.2.1) := fun _ _ => rfl
  have hz : linearOn v (fun p => p.2.2) := fun _ _ => rfl
  unfold Plane.real
  simp only [mul_comm _ (D:ℝ)]
  exact ((((hx.scale D).scale _).add ((hy.scale D).scale _)).add
    ((hz.scale D).scale _)).add (linearOn.const _)

theorem T.weak {v : T} {f : Plane} (h : v.fits f = true) (i : Vert) :
    0 ≤ f.eval (v.atV i) := by
  rw [T.fits,Bool.and_eq_true] at h
  exact of_decide_eq_true (v.at_all _ h.1 i)

theorem T.strict {v : T} {f : Plane} (h : v.fits f = true) :
    ∃ i, 0 < f.eval (v.atV i) := by
  rw [T.fits,Bool.and_eq_true] at h
  have hp : 0 < v.sum f.eval := of_decide_eq_true h.2
  have hp' : (0:ℝ) < v.sum f.eval := by exact_mod_cast hp
  rw [T.sum_eq] at hp'
  by_contra! hn
  exact hp'.not_ge (Finset.sum_nonpos (fun i _ => by exact_mod_cast hn i))

theorem T.interior {v : T} {f : Plane} (h : v.fits f = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    0 < f.real (point v.real l) := by
  obtain ⟨i,hi⟩ := T.strict h
  rw [f.linear _ l hl]
  simp only [T.real,Plane.real_eval]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl.nonneg j)
    (by dsimp; exact_mod_cast T.weak h j)) ⟨i,Finset.mem_univ _,mul_pos (hp i) (by dsimp; exact_mod_cast hi)⟩

structure Ordered (p : P) : Prop where
  xy : p.x ≤ p.y
  yz : p.y ≤ p.z
  total : p.x + p.y + p.z ≤ D

structure Domain (v : T) : Prop where
  ordered : ∀ i, Ordered (v.atV i)
  positive : ∃ i, 0 < (v.atV i).rem

theorem domain {v : T} (h : boundaries.all v.fits = true) : Domain v := by
  simp only [boundaries,List.all_cons,Bool.and_eq_true] at h
  refine ⟨fun i => ?_,?_⟩
  · have hx := T.weak h.2.1 i
    have hy := T.weak h.2.2.1 i
    have hz := T.weak h.2.2.2.1 i
    simp only [Plane.eval] at hx hy hz
    constructor <;> omega
  · obtain ⟨i,hi⟩ := T.strict h.2.2.2.1
    refine ⟨i,?_⟩
    simp only [Plane.eval] at hi
    unfold P.rem
    omega

theorem Ordered.len_eq {p : P} (h : Ordered p) :
    len p.real = p.rem / (D:ℝ) := by
  simp only [len,Cubature.residual,P.real,P.rem,Nat.cast_sub h.total,Nat.cast_add]
  have hd := Dpos.ne'
  field_simp
  ring

theorem Domain.lengths {v : T} (h : Domain v) (i : Vert) : 0 ≤ len (v.real i) := by
  rw [T.real,(h.ordered i).len_eq]
  exact div_nonneg (by positivity) Dpos.le

theorem Domain.interior {v : T} (h : Domain v) : ∃ i, 0 < len (v.real i) := by
  obtain ⟨i,hi⟩ := h.positive
  refine ⟨i,?_⟩
  rw [T.real,(h.ordered i).len_eq]
  exact div_pos (by exact_mod_cast hi) Dpos

end
end SpectralChen.Endpoint.Mesh
