import SpectralChen.Transfer.GlobalResolventBins

/-! E14 transport from the exact prime masses to larger shifts.
The hypothesis compares every terminal sum. Neither a comparison
prime by prime nor an artificial lower bound on nonempty bins is needed. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep

abbrev Charges := List (ℕ × ℝ)

def tail (u : ℕ) : Charges → ℝ
  | [] => 0
  | z :: L => (if u ≤ z.1 then z.2 else 0) + tail u L

def run (c : ℝ) (L : Charges) (P : Bounds) :=
  L.foldr (fun z Q => step c z.2 z.1 Q) P

def OrderedMass (L : Charges) :=
  (∀ z ∈ L, 0 < z.2) ∧ L.Pairwise (fun a b => b.1 ≤ a.1)

inductive Paid (cap : ℝ) (P : Bounds) : Charges → Bounds → Prop where
  | nil (hp : Valid cap P) : Paid cap P [] P
  | cons {L : Charges} {R Q : Bounds} {M : ℝ} {j : ℕ}
      (hprev : Paid cap P L R) (hM : 0 ≤ M) (hsorted : ∀ a ∈ L, a.1 ≤ j)
      (hq : Valid cap Q) (hblock : block cap (exp M - 1) j R Q ≤ Q) :
      Paid cap P ((j,M)::L) Q

variable {cap M x : ℝ} {P Q R : Bounds} {i j : ℕ} {L A B : Charges}

theorem tail_nonnegative (h : ∀ a ∈ L, 0 ≤ a.2) (u : ℕ) : 0 ≤ tail u L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [tail]
    apply add_nonneg _ (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    split
    · exact h a List.mem_cons_self
    · exact le_rfl

theorem tail_zero (hu : ∀ a ∈ L, a.1 < i) : tail i L = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [tail,ite_eq_right (hu a List.mem_cons_self).not_ge,zero_add]
    exact ih fun z hz => hu z (List.mem_cons_of_mem _ hz)

theorem tail_member (h : OrderedMass L) (a : ℕ × ℝ) (ha : a ∈ L) : 0 < tail a.1 L := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have ht : OrderedMass L :=
      ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp h.2).2⟩
    rw [tail]
    rcases List.mem_cons.mp ha with e|ha
    · subst b
      rw [ite_eq_left le_rfl]
      exact add_pos_of_pos_of_nonneg (h.1 _ List.mem_cons_self)
        (tail_nonnegative (fun z hz => (ht.1 z hz).le) _)
    · apply add_pos_of_nonneg_of_pos _ (ih ht ha)
      split
      · exact (h.1 _ List.mem_cons_self).le
      · exact le_rfl

theorem OrderedMass.valid (h : OrderedMass L) (hp : Valid cap P) (ha : Antitone P) :
    Valid cap (run cap L P) ∧ Antitone (run cap L P) := by
  induction L with
  | nil => exact ⟨hp,ha⟩
  | cons a L ih =>
    obtain ⟨hv,ht⟩ := ih ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz),
      (List.pairwise_cons.mp h.2).2⟩
    have hx := (h.1 a List.mem_cons_self).le
    exact ⟨valid_step hv hx,capacity_antitone hv ht hx⟩

theorem lift_mono {xs : List ℝ} (hx : ∀ x ∈ xs, 0 ≤ x) (hle : P ≤ Q) :
    advanceAll cap j xs P ≤ advanceAll cap j xs Q := by
  induction xs with
  | nil => exact hle
  | cons x xs ih =>
    exact step_mono (hx x List.mem_cons_self)
      (ih fun y hy => hx _ (List.mem_cons_of_mem _ hy))

/-- Fill the largest paid bin, splitting the last prime if necessary.
The list left for smaller bins still satisfies all its terminal inequalities. -/
theorem peel (ha : OrderedMass A) (hb : ∀ z ∈ B, 0 ≤ z.2) (hm : 0 ≤ M)
    (hj : ∀ z ∈ A, z.1 ≤ j) (ht : ∀ u, tail u A ≤ M + tail u B)
    (hp : Valid cap P) (hP : Antitone P) :
    ∃ (xs : List ℝ) (T : Charges), (∀ x ∈ xs, 0 ≤ x) ∧ xs.sum ≤ M ∧
      OrderedMass T ∧ (∀ u, tail u T ≤ tail u B) ∧
      run cap A P ≤ advanceAll cap j xs (run cap T P) := by
  induction A generalizing M with
  | nil =>
    exact ⟨[],[],by simp,hm,ha,tail_nonnegative hb,le_rfl⟩
  | cons a A ih =>
    have hx := ha.1 a List.mem_cons_self
    have hA : OrderedMass A := ⟨fun z hz => ha.1 z (List.mem_cons_of_mem _ hz),
      (List.pairwise_cons.mp ha.2).2⟩
    have htop := (List.pairwise_cons.mp ha.2).1
    have hij := hj a List.mem_cons_self
    obtain ⟨hv,hu⟩ := hA.valid hp hP
    by_cases h : a.2 ≤ M
    · have hnext : ∀ u, tail u A ≤ M - a.2 + tail u B := by
        intro u
        by_cases hh : u ≤ a.1
        · have ht' := ht u
          rw [tail,ite_eq_left hh] at ht'
          linarith
        · rw [tail_zero (fun z hz => lt_of_le_of_lt (htop z hz) (not_le.mp hh))]
          exact add_nonneg (sub_nonneg.mpr h) (tail_nonnegative hb u)
      obtain ⟨xs,T,hxs,hM,hT,hb',hle⟩ := ih hA (sub_nonneg.mpr h)
        (fun z hz => hj z (List.mem_cons_of_mem _ hz)) hnext
      refine ⟨a.2::xs,T,?_,by rw [List.sum_cons]; linarith,hT,hb',?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx.le
        · exact hxs _ hy
      · exact (shift_mono hv hu hx.le hij).trans (step_mono hx.le hle)
    · have hrem : 0 < a.2 - M := sub_pos.mpr (not_le.mp h)
      let T := (a.1,a.2-M)::A
      have hT : OrderedMass T := by
        refine ⟨?_,List.pairwise_cons.mpr ⟨htop,hA.2⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hrem
        · exact hA.1 z hz
      refine ⟨[M],T,by simpa using hm,by simp,hT,?_,?_⟩
      · intro u
        by_cases hh : u ≤ a.1
        · have ht' := ht u
          rw [tail,ite_eq_left hh] at ht'
          simp only [T,tail,ite_eq_left hh]
          linarith
        · rw [tail_zero (L:=T) (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl|hz
            · exact not_le.mp hh
            · exact lt_of_le_of_lt (htop z hz) (not_le.mp hh))]
          exact tail_nonnegative hb u
      · have he := split_step (j:=a.1) hv hrem.le hm
        rw [sub_add_cancel] at he
        obtain ⟨hv',hu'⟩ := hT.valid hp hP
        exact he.trans (shift_mono hv' hu' hm hij)

theorem Paid.valid (hp : Paid cap P L Q) : Valid cap Q := by
  cases hp with
  | nil h => exact h
  | cons _ _ _ h _ => exact h

theorem Paid.positive (hp : Paid cap P L Q) : ∀ z ∈ L, 0 ≤ z.2 := by
  induction hp with
  | nil => simp
  | cons _ hM _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hM
    · exact ih _ hz

theorem Paid.transport (hpay : Paid cap P B Q) (hp : Valid cap P) (hP : Antitone P)
    (ha : OrderedMass A) (ht : ∀ u, tail u A ≤ tail u B) :
    run cap A P ≤ Q := by
  induction hpay generalizing A with
  | nil =>
    cases A with
    | nil => exact le_rfl
    | cons z A => exact False.elim ((tail_member ha z List.mem_cons_self).not_ge (ht z.1))
  | @cons B R Q M j hprev hm hj hq hb ih =>
    have htop : ∀ z ∈ A, z.1 ≤ j := by
      intro z hz
      by_contra! h
      have hk := ht z.1
      rw [tail,ite_eq_right h.not_ge,tail_zero (fun a ha => lt_of_le_of_lt (hj a ha) h),zero_add] at hk
      exact (tail_member ha z hz).not_ge hk
    have ht' : ∀ u, tail u A ≤ M + tail u B := by
      intro u
      apply (ht u).trans
      rw [tail]
      exact add_le_add (by split <;> first | exact le_rfl | exact hm) le_rfl
    obtain ⟨xs,T,hxs,hM,hT,hb',hle⟩ := peel ha hprev.positive hm htop ht' hp hP
    exact hle.trans ((lift_mono hxs (ih hT hb')).trans (block_bound hprev.valid hq hxs hM hb))

def charges (f : ℕ → ℕ) (B : List ℕ) : Charges := B.map (fun p => (f p,mass p))

theorem charges_sorted {f : ℕ → ℕ} {B : List ℕ} (hf : B.Pairwise (fun a b => f b ≤ f a))
    (ho : ∀ p ∈ B, 3 ≤ p) : OrderedMass (charges f B) := by
  refine ⟨?_,List.pairwise_map.mpr hf⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  have hh : (3:ℝ) ≤ p := by exact_mod_cast ho p hp
  exact div_pos (by norm_num) (by linarith)

theorem Covers.run {D : Sample} {s t h : ℝ} {T J I B : List ℕ} {f : ℕ → ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : T = J ++ (B ++ I)) (ho : ∀ p ∈ T, 3 ≤ p) (hc₀ : Cap D s cap T)
    (hp : Valid cap P) (ha : Antitone P)
    (hj : ∀ p ∈ B, log p ≤ f p*h) (hf : B.Pairwise (fun a b => f b ≤ f a)) :
    Covers D s t h J (B ++ I) (Finite.run cap (charges f B) P) := by
  induction B generalizing J with
  | nil => simpa [Finite.run,charges] using hc
  | cons p B ih =>
    have he : T = J ++ p :: (B ++ I) := hr
    have hsub : (J ++ [p]) ++ B = J ++ (p::B) := by simp
    have hf' := (List.pairwise_cons.mp hf).2
    have hprev := ih (J:=J++[p]) (by rw [hsub]; exact hc) (by simp [he])
      (fun q h => hj q (List.mem_cons_of_mem _ h)) hf'
    have hvalid := ((charges_sorted hf' (fun q hq => ho q (by simp [he,hq]))).valid hp ha).1
    exact hprev.advance hs he ho hc₀ hvalid (hj p List.mem_cons_self)

theorem Covers.transport {D : Sample} {s t h : ℝ} {T J I B : List ℕ} {f : ℕ → ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : T = J ++ (B ++ I)) (ho : ∀ p ∈ T, 3 ≤ p) (hc₀ : Cap D s cap T)
    (hp : Valid cap P) (ha : Antitone P)
    (hj : ∀ p ∈ B, log p ≤ f p*h) (hf : B.Pairwise (fun a b => f b ≤ f a))
    (hpay : Paid cap P L Q) (ht : ∀ u, tail u (charges f B) ≤ tail u L) :
    Covers D s t h J (B ++ I) Q :=
  (hc.run hs hr ho hc₀ hp ha hj hf).mono (hpay.transport hp ha
    (charges_sorted hf (fun p hm => ho p (by simp [hr,hm]))) ht)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Covers.transport
#print axioms SpectralChen.Resolvent.Finite.Paid.transport
