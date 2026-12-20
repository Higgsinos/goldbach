import SpectralChen.Clocks.GlobalLaneRound

/-! Simultaneous two-sided price updates on all modulus budgets. -/
namespace SpectralChen.Lanes

structure Pair where
  u : Nat
  d : Nat
  deriving Inhabited

def Pair.bounded (n : Nat) (X : Pair) := Fits n X.u ∧ Fits n X.d
def Pair.check (n : Nat) (X : Pair) := ok n X.u && ok n X.d
def Pair.wide (n : Nat) (X : Pair) := (∀ i < n, lane X.u i < 3*lim) ∧ Fits n X.d

def start (n c b : Nat) : Pair := ⟨fill n b,fill n c⟩
def top (n c a : Nat) (X : Pair) : Pair :=
  ⟨rise n a X.u (fill n c), fill n c⟩
def step (n c a j : Nat) (X Y : Pair) : Pair :=
  ⟨rise n a X.u (slide j c Y.d),
    meet n (fill n c) (fill j c + rise n a X.d (slide j 0 Y.u))⟩
def cross (n c a j : Nat) (X : Pair) : Nat → Pair
  | 0 => top n c a X
  | m+1 => step n c a j X (cross n c a j X m)
def head (n j R : Nat) (X : Pair) : Pair :=
  let gate := (1 <<< (width*j))-1
  ⟨(X.u &&& gate) + (meet n X.u R - (meet n X.u R &&& gate)),
   (X.d &&& gate) + (meet n X.d R - (meet n X.d R &&& gate))⟩

variable {n c a b j i : Nat} {X Y : Pair}

theorem Pair.check_spec (h : X.check n = true) : X.bounded n :=
  ⟨ok_spec (Bool.and_eq_true _ _ |>.mp h).1,ok_spec (Bool.and_eq_true _ _ |>.mp h).2⟩

theorem Pair.bounded.wide (hx : X.bounded n) : X.wide n := by
  refine ⟨?_,hx.2⟩
  intro i hi
  have := hx.1 i hi
  omega

theorem lane_start (hi : i < n) (hc : c < lim) (hb : b < lim) :
    lane (start n c b).u i = b ∧ lane (start n c b).d i = c :=
  ⟨lane_fill hi (Nat.lt_trans hb lB),lane_fill hi (Nat.lt_trans hc lB)⟩

theorem lane_top_u (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (hi : i < n) :
    lane (top n c a X).u i = inc a (lane X.u i) c := by
  simp only [top,rise_spec (fits_wide hx.1) (fits_wide (fits_fill n hc)) ha hi,
    lane_fill hi (Nat.lt_trans hc lB)]

theorem lane_top_d (hc : c < lim) (hi : i < n) (a : Nat) (X : Pair) :
    lane (top n c a X).d i = c := lane_fill hi (Nat.lt_trans hc lB)

theorem top_wide (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) :
    (top n c a X).wide n := by
  refine ⟨?_,fits_fill _ hc⟩
  intro i hi
  rw [lane_top_u hx hc ha hi]
  exact fits_inc ha (hx.1 i hi) hc

theorem lane_step_u (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (hi : i < n) (j : Nat) :
    lane (step n c a j X Y).u i =
      inc a (lane X.u i) (if j ≤ i then lane Y.d (i-j) else c) := by
  simp only [step,rise_spec (fits_wide hx.1) (fits_wide (hy.2.slide j hc)) ha hi,
    lane_slide (Nat.lt_trans hc lB)]

theorem lane_fill_high (h : j ≤ i) (hc : c < B) : lane (fill j c) i = 0 := by
  have ht : fill j c < B^i :=
    Nat.lt_of_lt_of_le (fill_lt j hc) (Nat.pow_le_pow_right bp h)
  rw [lane,Nat.div_eq_of_lt ht,Nat.zero_mod]

theorem lane_step_d (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (hi : i < n) (j : Nat) :
    lane (step n c a j X Y).d i =
      if j ≤ i then min c (inc a (lane X.d i) (lane Y.u (i-j))) else c := by
  have hz : ∀ k < n, lane (slide j 0 Y.u) k < 3*lim := by
    intro k hk
    rw [lane_slide bp]
    split
    · exact hy.1 _ (by omega)
    · decide
  have hz' : ∀ k < n, lane (slide j 0 Y.u) k < 8*lim := by
    intro k hk
    have := hz k hk
    omega
  have h' {k : Nat} (hk : k < n) := rise_spec (fits_wide hx.2) hz' ha hk
  have hB := Nat.lt_trans hc lB
  have h₂ : ∀ k < n, lane (fill j c) k + lane (rise n a X.d (slide j 0 Y.u)) k < guard := by
    intro k hk
    rw [h' hk]
    have hh := upper_inc ha (hx.2 k hk) (hz k hk)
    have hs : lane (fill j c) k < lim := by
      by_cases h : k < j
      · rwa [lane_fill h hB]
      rw [lane_fill_high (Nat.le_of_not_gt h) hB]
      decide
    exact Nat.lt_trans (Nat.add_lt_add hs hh) (by decide)
  have hh : ∀ k < n, lane (fill j c) k + lane (rise n a X.d (slide j 0 Y.u)) k < B :=
    fun _ hk => Nat.lt_trans (h₂ _ hk) guard_lt
  have hs : Small n (fill j c + rise n a X.d (slide j 0 Y.u)) := by
    intro k hk
    rw [lane_add hk hh]
    exact h₂ k hk
  change lane (meet _ _ _) _ = _
  rw [lane_meet (fits_fill n hc).small hs hi,lane_fill hi hB,lane_add hi hh,h' hi,lane_slide bp]
  split
  · rw [lane_fill_high (by assumption) hB,Nat.zero_add]
  · rw [lane_fill (by omega : i < j) hB]
    omega

theorem step_wide (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (j : Nat) : (step n c a j X Y).wide n := by
  constructor
  · intro i hi
    rw [lane_step_u hx hy hc ha hi]
    apply fits_inc ha (hx.1 i hi)
    split
    · exact hy.2 _ (by omega)
    · exact hc
  · intro i hi
    rw [lane_step_d hx hy hc ha hi]
    split <;> omega

theorem cross_wide (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (j m : Nat) :
    (cross n c a j X m).wide n := by
  induction m with
  | zero => exact top_wide hx hc ha
  | succ m ih => exact step_wide hx ih hc ha _

end SpectralChen.Lanes
