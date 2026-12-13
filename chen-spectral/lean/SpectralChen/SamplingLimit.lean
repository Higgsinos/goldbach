import SpectralChen.SamplingValid
import SpectralChen.SamplingTracks
import SpectralChen.SamplingAE
import SpectralChen.SamplingStep

/-!
# Coupling logarithmic prime marks to the ordered lengths

A fixed interior path on the unit cube is used at all N. Each internal
normalization tends to one. The last prime contributes the reciprocal
of the terminal residual length.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Topology Classical

lemma initial : Scale (fun _ => 1) 1 where
  pos := zero_lt_one
  valid := (eventually_ge_atTop 1).mono (fun _ h => ⟨le_rfl,h⟩)
  limit := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    simp [width,height,hl.ne']

def Interior (n : ℕ) (r : Stream) := ∀ i : ℕ, i ≤ n → r i ∈ Set.Ioo (0:ℝ) 1

variable {d : ℕ → ℕ} {z : ℝ} {n : ℕ} {r : Stream}

lemma Interior.first (hr : Interior n r) : r 0 ∈ Set.Ioo (0:ℝ) 1 := hr 0 (Nat.zero_le _)

lemma Interior.tail (hr : Interior (n+1) r) : Interior n (rest r) :=
  fun i hi => hr (i+1) (Nat.succ_le_succ hi)

lemma Interior.clip (hr : Interior n r) : Shape.clip (r 0) = r 0 :=
  (congrArg (fun t : ℝ => min t 1) (max_eq_left hr.first.1.le)).trans
    (min_eq_left hr.first.2.le)

theorem Scale.good (h : Scale d z) (hr : Interior n r) :
    ∀ᶠ N : ℕ in atTop, Good n N (d N) r := by
  induction n generalizing d z r with
  | zero => exact h.final_mem hr.first
  | succ n ih =>
    filter_upwards [h.next_mem hr.first,ih (h.next hr.first) hr.tail] with N hp ht
    exact ⟨hp,ht⟩

theorem Scale.tracks (h : Scale d z) (hr : Interior n r) :
    Tracks (fun N => marks n N (d N) r) (lengths n r z) := by
  induction n generalizing d z r with
  | zero => exact Tracks.cons (h.final_tends hr.first) .nil
  | succ n ih =>
    rw [lengths,hr.clip]
    exact Tracks.cons (h.next_tends hr.first) (ih (h.next hr.first) hr.tail)

theorem Scale.total (h : Scale d z) (hr : Interior n r) :
    Tendsto (fun N => Wave.len N (draws n N (d N) r).prod) atTop (𝓝 z) := by
  have ht := (h.tracks hr).sum
  rw [lengths_sum] at ht
  exact ht.congr' ((h.good hr).mono (fun _ hv => hv.log_length))

theorem Scale.score_limit (h : Scale d z) (hr : Interior n r) :
    Tendsto (fun N => score n N (d N) r) atTop (𝓝 (residual n r z)⁻¹) := by
  induction n generalizing d z r with
  | zero =>
    refine h.last.congr' ?_
    filter_upwards [h.final_mem hr.first] with N hp
    rw [score,ite_eq_right ((positive_last _ _).index _ hp).ne']
  | succ n ih =>
    have hq := h.budget_limit.div (h.total hr) h.pos.ne'
    have hl := hq.mul (ih (h.next hr.first) hr.tail)
    rw [div_self h.pos.ne',one_mul] at hl
    rw [Shape.residual,hr.clip]
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hv := (log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)).ne'
    let S := score n N (d N*nextPrime N (d N) (r 0)) (rest r)
    let L := log (draws (n+1) N (d N) r).prod
    change budget N (d N) / log N / (L / log N) * S = budget N (d N) * S / L
    rw [div_div_div_cancel_right₀ hv]
    ring

def observation (F : Form) (j n N : ℕ) (r : Stream) :=
  readout n N 1 (sample j F N) r

theorem path_limit {F : Form} (hf : Stable F) {j : ℕ} (hj : n ≤ j) :
    ∀ᵐ r ∂cube (n+1), Tendsto (fun N => observation F j n N r)
      atTop (𝓝 (layerFunction F j n r)) := by
  filter_upwards [ae_paths n j] with r hr
  obtain ⟨hi,hn,ha⟩ := hr
  have hi' : Interior n r := hi
  have hm := initial.tracks hi'
  have ht := (initial.score_limit hi').mul (hm.test hf (fun N => marks_nonneg n N 1 r))
  simp only [layerFunction, compactSet, Set.mem_ofPred_eq,hn,hj,true_and,liftShape]
  split
  · next yes =>
    refine ht.congr' ?_
    filter_upwards [initial.good hi',hm.good ha] with N hg hcut
    rw [observation,readout,hg.sample_eq hf hj,ite_eq_left (hcut.mpr yes)]
  · next no =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [initial.good hi',hm.good ha] with N hg hcut
    rw [observation,readout,hg.sample_eq hf hj,ite_eq_right (mt hcut.mp no),mul_zero]

end SpectralChen.Sampling
