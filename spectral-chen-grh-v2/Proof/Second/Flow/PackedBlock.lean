import Second.Early.Packed

namespace Second.Flow.Compact
open Second.Early SpectralChen.Lanes

structure BlockGrid where
  up : Pack
  down : Pack

namespace BlockGrid

def read (g : BlockGrid) (s : Bool) (i : ℕ) : AffineNat := (if s then g.down else g.up).read i
def fit (n : ℕ) (g : BlockGrid) : Prop := g.up.fit n ∧ g.down.fit n
def ok (n : ℕ) (g : BlockGrid) : Bool := g.up.ok n && g.down.ok n

def slicePack (p : Pack) (off : ℕ) : Pack := ⟨p.c₀/B^off,p.c₁/B^off⟩

def slice (g : BlockGrid) (off : ℕ) : BlockGrid := ⟨slicePack g.up off,slicePack g.down off⟩

def trimPack (p : Pack) (n : ℕ) : Pack := ⟨clip n p.c₀,clip n p.c₁⟩

def trim (g : BlockGrid) (n : ℕ) : BlockGrid := ⟨trimPack g.up n,trimPack g.down n⟩

lemma trimPack_read (p : Pack) {n i : ℕ} (hi : i<n) :
    (trimPack p n).read i=p.read i := by simp [trimPack,Pack.read,lane_clip hi]

lemma trim_read (g : BlockGrid) {n i : ℕ} (hi : i<n) (b : Bool) :
    (g.trim n).read b i = g.read b i := by cases b <;> simp [trim,read,trimPack_read _ hi]

def appendPack (p q : Pack) (off : ℕ) : Pack :=
  ⟨clip off p.c₀+B^off*q.c₀, clip off p.c₁+B^off*q.c₁⟩

def append (g h : BlockGrid) (off : ℕ) : BlockGrid :=
  ⟨appendPack g.up h.up off,appendPack g.down h.down off⟩

def const (n : ℕ) (u d : AffineNat) : BlockGrid := ⟨Pack.const n u,Pack.const n d⟩

lemma lane_slice (x off i : ℕ) : lane (x/B^off) i = lane x (off+i) := by
  unfold lane
  rw [Nat.div_div_eq_div_mul,←Nat.pow_add]

lemma slicePack_read (p : Pack) (off i : ℕ) : (slicePack p off).read i = p.read (off+i) := by
  simp [slicePack,Pack.read,lane_slice]

lemma slice_read (g : BlockGrid) (off i : ℕ) (b : Bool) : (g.slice off).read b i = g.read b (off+i) := by
  cases b <;> simp [slice,read,slicePack_read]

lemma slicePack_fit {p : Pack} {n off d : ℕ} (hp : p.fit n) (hd : off+d ≤ n) :
    (slicePack p off).fit d := by
  exact ⟨fun i hi => by rw [slicePack,lane_slice]; exact hp.1 _ (by omega),
    fun i hi => by rw [slicePack,lane_slice]; exact hp.2 _ (by omega)⟩

lemma slice_fit {g : BlockGrid} {n off d : ℕ} (hg : g.fit n) (hd : off+d ≤ n) :
    (g.slice off).fit d := ⟨slicePack_fit hg.1 hd,slicePack_fit hg.2 hd⟩

lemma lane_append (x y off i : ℕ) :
    lane (clip off x+B^off*y) i = if i<off then lane x i else lane y (i-off) := by
  have hc : B^off*y = B^off*y-clip off (B^off*y) := by
    rw [clip_eq,Nat.mul_mod_right, Nat.sub_zero]
  rw [hc,lane_merge]
  by_cases hi : i<off
  · simp [hi,not_le.mpr hi]
  · simp only [hi,ite_false,not_lt.mp hi,ite_true]
    have he : i=off+(i-off) := by omega
    unfold lane
    conv_lhs => rw [he,Nat.pow_add,Nat.mul_div_mul_left _ _ (bn off)]

lemma appendPack_read (p q : Pack) (off i : ℕ) :
    (appendPack p q off).read i = if i<off then p.read i else q.read (i-off) := by
  unfold appendPack Pack.read
  rw [lane_append,lane_append]
  split <;> rfl

lemma append_read (g h : BlockGrid) (off i : ℕ) (b : Bool) :
    (g.append h off).read b i = if i<off then g.read b i else h.read b (i-off) := by
  cases b <;> simp [read,append,appendPack_read]

lemma fit_of_ok {n : ℕ} {g : BlockGrid} (h : g.ok n=true) : g.fit n := by
  simp only [ok,Bool.and_eq_true] at h
  exact ⟨Pack.fit_of_ok h.1,Pack.fit_of_ok h.2⟩

def chunk (n m b : ℕ) (cap : AffineNat) (first : Bool) (old prev : BlockGrid) : BlockGrid :=
  let c := Pack.const n cap
  let u := Pack.move n m b old.up (if first then c else prev.down)
  let d := if first then c else Pack.choose n (Pack.move n m b old.down prev.up) c
  ⟨u,d⟩

/-- Each call constructs the next height block, of length at most the clock
shift. Only the preceding block feeds the opposite sign. -/
def step (n j m b : ℕ) (cap : AffineNat) (old acc : BlockGrid) (t : ℕ) : BlockGrid :=
  let off := t*j
  let len := min j (n-off)
  let next := chunk len m b cap (decide (t=0)) (old.slice off) (acc.slice (off-j))
  acc.append (trim next len) off

def blocks (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) : ℕ → BlockGrid
  | 0 => ⟨⟨0,0⟩,⟨0,0⟩⟩
  | t+1 => step n j m b cap old (blocks n j m b cap old t) t

def run (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) : BlockGrid :=
  blocks n j m b cap old (ceilNat n j)

/-- Record fit checks on the actually used prefix at each block. -/
def guarded (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) : ℕ → Bool
  | 0 => true
  | t+1 => guarded n j m b cap old t && (blocks n j m b cap old (t+1)).ok (min n ((t+1)*j))

lemma guarded_prefix {n j m b : ℕ} {cap : AffineNat} {old : BlockGrid} {t : ℕ}
    (h : guarded n j m b cap old t=true) :
    ∀ k ≤ t, (blocks n j m b cap old k).fit (min n (k*j)) := by
  induction t with
  | zero =>
    intro k hk
    have hk' : k=0 := by omega
    subst k
    exact ⟨⟨fun i hi => by omega,fun i hi => by omega⟩,⟨fun i hi => by omega,fun i hi => by omega⟩⟩
  | succ t ih =>
    simp only [guarded,Bool.and_eq_true] at h
    intro k hk
    by_cases hkt : k≤t
    · exact ih h.1 k hkt
    · have he : k=t+1 := by omega
      subst k
      exact fit_of_ok h.2

/-- A single pass constructs the grid and simultaneously checks all used
prefixes. -/
def checkedBlocks (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) : ℕ → Bool × BlockGrid
  | 0 => (true,⟨⟨0,0⟩,⟨0,0⟩⟩)
  | t+1 =>
    let prev := checkedBlocks n j m b cap old t
    let Q := step n j m b cap old prev.2 t
    (prev.1 && Q.ok (min n ((t+1)*j)),Q)

lemma checkedBlocks_spec (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) (t : ℕ) :
    (checkedBlocks n j m b cap old t).2=blocks n j m b cap old t ∧
      (checkedBlocks n j m b cap old t).1=guarded n j m b cap old t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => simp [checkedBlocks,blocks,guarded,ih.1,ih.2]

def checkedRun (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) : Bool × BlockGrid :=
  checkedBlocks n j m b cap old (ceilNat n j)

lemma checkedRun_spec (n j m b : ℕ) (cap : AffineNat) (old : BlockGrid) :
    (checkedRun n j m b cap old).2=run n j m b cap old ∧
      (checkedRun n j m b cap old).1=guarded n j m b cap old (ceilNat n j) :=
  checkedBlocks_spec n j m b cap old _

end BlockGrid
end Second.Flow.Compact
