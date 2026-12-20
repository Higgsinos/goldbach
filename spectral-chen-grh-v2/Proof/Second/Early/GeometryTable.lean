import Second.Early.Data03
import Second.Early.Data45
import Second.Early.Compare02
import Second.Early.Data02

/-! Integer endpoint coverage and cell geometry. The real logarithm is
only located between two adjacent rational endpoints. -/
namespace Second.Early

def continuous (left right : ℕ) (lo hi : α → ℕ) : List α → Bool
  | [] => decide (left=right)
  | r::rs => decide (lo r=left ∧ left < hi r) && continuous (hi r) right lo hi rs

theorem continuous_cover {left right : ℕ} {lo hi : α → ℕ} {rs : List α}
    (h : continuous left right lo hi rs=true) {x : ℝ}
    (hl : (left:ℝ) ≤ x) (hr : x < right) :
    ∃ r ∈ rs,(lo r:ℝ) ≤ x ∧ x < hi r := by
  induction rs generalizing left with
  | nil =>
    have h' : left=right := of_decide_eq_true h
    subst right
    linarith
  | cons r rs ih =>
    simp only [continuous,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hx : x < (hi r:ℝ)
    · exact ⟨r,by simp,by simpa [h.1.1] using hl,hx⟩
    · obtain ⟨s,hs,hs'⟩ := ih h.2 (le_of_not_gt hx)
      exact ⟨s,List.mem_cons_of_mem _ hs,hs'⟩

def allRows45 : List Row45 := groups45.flatMap Group45.rows
def allRows03 : List Row03 :=
  let rs := groups03.flatMap Group03.rows
  rs.filter (fun r => decide (r.lo<11600)) ++ rs.filter (fun r => decide (r.lo=11600)) ++
    rs.filter (fun r => decide (11600<r.lo))

theorem coverage45 {x : ℝ} (hl : (5411:ℝ)/128 ≤ x) (hr : x < 56) :
    ∃ g ∈ groups45,∃ r ∈ g.rows,(r.lo:ℝ)/128 ≤ x ∧ x < (r.hi:ℝ)/128 := by
  have h : continuous 5411 7168 Row45.lo Row45.hi allRows45=true := by decide +kernel
  obtain ⟨r,hr',hl',hh'⟩ := continuous_cover h (x:=128*x) (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨g,hg,hg'⟩ := List.mem_flatMap.mp hr'
  exact ⟨g,hg,r,hg',by linarith,by linarith⟩

theorem coverage03 {x : ℝ} (hl : 21 ≤ x) (hr : x < 16950/400) :
    ∃ g ∈ groups03,∃ r ∈ g.rows,(r.lo:ℝ)/400 ≤ x ∧ x < (r.hi:ℝ)/400 := by
  have h : continuous 8400 16950 Row03.lo Row03.hi allRows03=true := by decide +kernel
  obtain ⟨r,hr',hl',hh'⟩ := continuous_cover h (x:=400*x) (by norm_num; linarith) (by norm_num; linarith)
  have hp : r ∈ groups03.flatMap Group03.rows := by
    simp only [allRows03,List.mem_append,List.mem_filter] at hr'
    tauto
  obtain ⟨g,hg,hg'⟩ := List.mem_flatMap.mp hp
  exact ⟨g,hg,r,hg',by linarith,by linarith⟩

theorem coverage02 {x : ℝ} (hl : 14 ≤ x) (hr : x < 21) :
    ∃ r ∈ rows02,(r.left:ℝ)/16 ≤ x ∧ x < ((r.left+1:ℕ):ℝ)/16 := by
  have h : continuous 224 336 Row02.left (fun r => r.left+1) rows02=true := by decide +kernel
  obtain ⟨r,hr',hl',hh'⟩ := continuous_cover h (x:=16*x) (by norm_num; linarith) (by norm_num; linarith)
  exact ⟨r,hr',by linarith,by linarith⟩

def validGeometry45 (g : Group45) (r : Row45) : Prop :=
    5411 ≤ r.lo ∧ r.hi ≤ 7168 ∧ r.lo < r.hi ∧ r.hi ≤ 128*g.H ∧
    r.Z ≤ r.Y ∧ r.hi ≤ r.Z+3*r.Y ∧ r.hi ≤ 19*r.Z ∧ 10*r.Z ≤ r.lo ∧
    (r.Z=520 ∧ g.count=15 ∨ r.Z=552 ∧ g.count=20 ∨ r.Z=624 ∧ g.count=30) ∧
    r.lo/8 ≤ 16*g.H ∧ r.Y/4 ≤ r.lo/8

def validGeometry03 (g : Group03) (r : Row03) : Prop :=
    8400 ≤ r.lo ∧ r.hi ≤ 16950 ∧ r.lo < r.hi ∧ 2*r.hi ≤ 25*g.H ∧
    r.Z ≤ r.Y ∧ r.hi ≤ 25*(r.Z+3*r.Y) ∧ r.hi ≤ 475*r.Z ∧
    r.lo*2/25 ≤ g.H ∧ 4*r.Y ≤ r.lo*2/25 ∧ 40 ≤ r.Z ∧ r.Z ≤ 69

instance (g : Group45) (r : Row45) : Decidable (validGeometry45 g r) := by
  unfold validGeometry45
  infer_instance

instance (g : Group03) (r : Row03) : Decidable (validGeometry03 g r) := by
  unfold validGeometry03
  infer_instance

theorem geometry45_checked : groups45.all (fun g => g.rows.all (fun r => decide (validGeometry45 g r)))=true := by
  decide +kernel

theorem geometry03_checked : groups03.all (fun g => g.rows.all (fun r => decide (validGeometry03 g r)))=true := by
  decide +kernel

theorem geometry45 {g : Group45} {r : Row45} (hg : g ∈ groups45) (hr : r ∈ g.rows) :
    validGeometry45 g r := by
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp geometry45_checked) g hg)) r hr)

theorem geometry03 {g : Group03} {r : Row03} (hg : g ∈ groups03) (hr : r ∈ g.rows) :
    validGeometry03 g r := by
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp geometry03_checked) g hg)) r hr)

end Second.Early

