import Chen.Finite.BinaryBits

/-! A geometric word is a finite union of equally spaced positions.
The mask excludes every multiple after the initial occurrence. -/
namespace SignedReflection.FiniteBits
variable {d k j m x n : Nat}

theorem period (hd : 0 < d) (k : Nat) :
    (2^d - 1) * stripes d k + 1 = 2^(d*k) := by
  have h : (2:Nat)^d - 1 ∣ 2^(d*k)-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      have h₀ := Nat.two_pow_pos (d*k)
      have he : 2^(d*k) = (2^d - 1)*a + 1 := by omega
      refine ⟨2^d*a+1,?_⟩
      rw [Nat.mul_succ, Nat.pow_add,he,Nat.add_mul,Nat.one_mul,
        Nat.mul_add (2^d-1),Nat.mul_one,Nat.mul_right_comm _ a,Nat.mul_assoc]
      have h₁ := Nat.two_pow_pos d
      omega
  unfold stripes
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  rw [Nat.mul_div_cancel' h,Nat.sub_add_cancel (Nat.two_pow_pos _)]

theorem next (hd : 0 < d) (k : Nat) :
    stripes d (k+1) = 2^d * stripes d k + 1 := by
  have hp := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d - 1 by omega)
  have h1 := period hd (k+1)
  rw [Nat.mul_succ,Nat.pow_add,←period hd k,Nat.add_mul,Nat.one_mul,
    Nat.mul_right_comm _ (stripes d k),Nat.mul_assoc] at h1
  rw [Nat.mul_add (2^d-1),Nat.mul_one]
  omega

theorem stripe_bit (hd : 0 < d) (hj : j < k) : (stripes d k).testBit (d*j) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [next hd,Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (Nat.ne_of_gt hd))]
    cases j with
    | zero => simp [hd]
    | succ j =>
      rw [Nat.mul_succ,ite_eq_right (by omega),Nat.add_sub_cancel]
      exact ih (by omega)

theorem excluded (hd : 0 < d) (hdx : d ∣ x) (h : d < x) (hx : x ≤ bound) :
    (strike d).testBit x = true := by
  have he := Nat.mul_div_cancel' hdx
  have h2 : 2 ≤ x/d := by
    apply Nat.le_of_not_gt
    intro hc
    have hu : d*(x/d) ≤ d*1 := Nat.mul_le_mul_left _ (by omega)
    rw [he,Nat.mul_one] at hu
    omega
  have hl : 2*d ≤ x := by
    have hu := Nat.mul_le_mul_left d h2
    rwa [he,Nat.mul_comm d 2] at hu
  have hlow : x-2*d = d*(x/d-2) := by
    rw [Nat.mul_sub,he,Nat.mul_comm d 2]
  rw [strike,Nat.testBit_shiftLeft,decide_eq_true hl,Bool.true_and,hlow]
  exact stripe_bit hd (by have := Nat.div_le_div_right (c:=d) hx;omega)

theorem found (f : Nat → Nat) (xs : List Nat) :
    (combine f xs).testBit n = true ↔ ∃ p ∈ xs, (f p).testBit n = true := by
  induction xs with
  | nil => simp [combine]
  | cons a xs ih =>
    rw [combine,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [List.mem_cons,or_and_right,exists_or]

theorem goal_bit (ha : n ≤ m) (hm : m ≤ bound) (hn : n%2=0) (he : m%2=0) :
    (goal n).testBit m = true := by
  rw [goal,Nat.testBit_shiftLeft,decide_eq_true ha,Bool.true_and,
    show m-n = 2*((m-n)/2) by omega]
  exact stripe_bit (by decide) (by omega)

theorem witness (b : Block) (a : Nat) (hb : blockOK a b = true)
    (ha : a ≤ m) (hm : m ≤ bound) (he : m%2=0) (hea : a%2=0) :
    ∃ p, b.lo ≤ p ∧ p ≤ b.hi ∧ p ≤ m ∧ candidates.testBit p = true ∧
      candidates.testBit (m-p) = true := by
  simp only [blockOK,Bool.and_eq_true,beq_iff_eq] at hb
  have hh := congrArg (fun t : Nat => t.testBit m) hb.2
  simp only [Nat.testBit_and,goal_bit ha hm hea he,Bool.and_true] at hh
  obtain ⟨p,hp,hy⟩ := (found _ _).mp hh
  have h₁ := List.all_eq_true.mp hb.1 p hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at h₁
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hy
  exact ⟨p,h₁.1.1,h₁.1.2,hy.1,h₁.2,hy.2⟩

#print axioms witness
#print axioms excluded
end SignedReflection.FiniteBits
