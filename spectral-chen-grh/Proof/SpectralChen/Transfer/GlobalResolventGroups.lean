import SpectralChen.Transfer.GlobalResolventOpening

/-! Group data for S09. The numeric checks certify the two factors
and the common time cutoff. Membership of the actual input cells
is handled separately. -/
namespace SpectralChen.Resolvent.Finite
open Real Lanes

def s09Group : ℕ → OpeningGroup
  | 0 => ⟨106,112,32,1793,1056739436767595,5650970340501872,4760,256,5044770353521156,584108143233⟩
  | 1 => ⟨112,122,32,1953,1064232852198692,5673101312075874,4992,256,5054639151818851,371281725536⟩
  | 2 => ⟨122,132,32,2113,1061437560948519,5678856770443000,5376,256,5057202510801553,175381068788⟩
  | 3 => ⟨132,160,32,2561,1068463877262696,5678381526847444,5664,256,5056990896608147,99929120779⟩
  | 4 => ⟨160,228,32,3649,1116868038954272,5777842152131267,6784,256,5101086919798949,11211736625⟩
  | 5 => ⟨228,350,16,2801,1265524203760568,5961691408545326,8704,256,5181608939897205,263674774⟩
  | 6 => ⟨350,502,8,2009,1296888571759562,5998158889879243,13312,256,5197432649045989,32542⟩
  | 7 => ⟨502,900,8,3601,1308752439324421,5970101691511144,18432,256,5185262553936259,3⟩
  | 8 => ⟨900,1600,4,3201,1301602962421843,6014007063186828,34304,256,5204294377605070,2⟩
  | _ => ⟨1600,4600,2,4601,1260105641405294,6010912786669965,61696,256,5202955370383588,2⟩

namespace OpeningGroup
variable (z : OpeningGroup) {fast slow : ℕ}

def valid := decide (0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    2*(S*prec)^2 ≤ (z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim)

theorem valid_spec (h : z.valid = true) :
    0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    2*(S*prec)^2 ≤ (z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim :=
  of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 10) : (s09Group i).valid = true := by
  interval_cases i <;> decide +kernel

theorem covers_range (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (k : ℕ) (hk : k*(1/(z.K:ℝ)) ≤ z.H/2) : k < z.n := by
  have hm : (z.H:ℝ)*z.K < 2*z.n := by exact_mod_cast (z.valid_spec h).2.2.2.2.1
  have hp := ht.pos
  rw [←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at hk
  exact_mod_cast (show (k:ℝ) < z.n by linarith)

theorem seed_val (ref : Bool) :
    val (z.seed ref) = (if ref then 13 else 2) * (z.H:ℝ) := by
  have hs := positive
  cases ref <;> simp [seed,val,hs.ne',mul_div_cancel_right₀]

theorem cap_le (ref : Bool) :
    (if ref then (1.007:ℝ) else 1.0005) ≤ val (capInt ref) := by
  cases ref <;> norm_num [val,capInt,ceilQuot,S]

theorem prime_receipt (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check false fast slow = true) :
    Head 1.0005 (1/z.K) z.H (2*z.H) (primePrice (1/z.K) z.H)
      opening (view z.n 1.0005 (z.first false fast slow)) :=
  (z.check_ok false fast slow hc).1.head (major_prime _ _) ht (by decide)
    (z.valid_spec h).2.2.2.2.2.2 (by norm_num) (cap_le false)
    (z.seed_val false).symm.le (z.covers_range h ht)

theorem reflected_receipt (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check true fast slow = true) :
    Head 1.007 (1/z.K) z.H (13*z.H)
      (productPrice (1/z.K) z.H (val z.W) (z.G/z.d) (val z.m))
      opening (view z.n 1.007 (z.first true fast slow)) := by
  obtain ⟨hm,hd,hs,hb,_,hseed,_⟩ := z.valid_spec h
  have hs' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
    have hv := positive
    have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hs
    unfold val
    field_simp
    exact hw
  exact (z.check_ok true fast slow hc).1.head
    (major_product _ _ hm le_rfl hs' hd le_rfl hb) ht (by decide) hseed
      (by norm_num) (cap_le true) (z.seed_val true).symm.le (z.covers_range h ht)

open SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered

variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_cover (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check false fast slow = true) (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (z.first false fast slow)) :=
  prime_head B G htime hr he hmin (z.prime_receipt h ht hc)

theorem reflected_cover (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check true fast slow = true) (hs : ReflectInput c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (z.first true fast slow)) :=
  reflected_head hs r he (z.reflected_receipt h ht hc)

end OpeningGroup
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.prime_cover
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.reflected_cover
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.all_valid
