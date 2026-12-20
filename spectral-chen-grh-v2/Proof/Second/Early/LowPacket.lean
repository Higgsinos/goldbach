import Second.Early.LowGram
import Second.Early.LowSpectralIntegral
import Chen.Estimates.Early.ReciprocalMicroPackets

/-! The small-frame price is the cost of its exact ordered spectral
integral. Its arithmetic certificate is independently verified in the
finite prime-residue packet. Here it is read against the new physical
row and its reflected majorant weight. -/
namespace Second.Early
noncomputable section
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro
open SpectralChen.Resolvent.Finite (prec lower prec_pos lower_le)
open SpectralChen.Intervals.Rows (V)

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

private lemma lowScaleFinal {m N b v E t X U : ℝ} (hb : 0 ≤ b) (hm : 0 < m)
    (hN : m ≤ N) (hE : 0 < E) (ht : 1 ≤ t)
    (hh : 6*b*(28*E^3+X*m) ≤ 1600*m*E*v*U) :
    b/400*7 + b/400/4*(N/E^3*(t*X)) ≤ N*(v/E*t)/6*(U/E) := by
  have ht' : 0 < t := by linarith
  have hp : 0 < N := hm.trans_le hN
  have hh' : b/400*7 + b/400/4*(m/E^3*X) ≤ m*(v/E)/6*(U/E) := by
    field_simp
    linarith
  have h0 : 1 ≤ N/m*t := one_le_mul_of_one_le_of_one_le ((one_le_div hm).mpr hN) ht
  apply le_trans (b:=N/m*t*(b/400*7 + b/400/4*(m/E^3*X)))
  · rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) h0) (le_of_eq (by field_simp))
  exact (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ N/m*t)).trans_eq (by field_simp)


theorem packet_low_reflected (G : GRH) (p : Packet) (hk : verified p = true) (N : ℕ) (hn : 0 < N)
    (ha : (p.r.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.r.hi:ℝ)/400)
    (row : Second.Rows.Cell N)
    (hcut : ∀ q : ℕ,q.Prime → row.Z<log q → (p.r.iz:ℝ)/16<log q)
    (hY : row.Y=(p.r.iy:ℝ)/16) (hB : row.b=(p.r.hi:ℝ)/400)
    (hNorm : row.Bstar=((N:ℝ)/6)*V N (exp ((p.r.iz:ℝ)/16))) :
    row.F₃ ≤ (p.r.m:ℝ)/10000000000 := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hi,hz,hy,hb',hYpacket,hD,hA,hq,hl,hs,hc,hc',hd,hd',hm,hm',hsafe⟩,h₁⟩,h₂⟩ := hk
  have hpos : (25:ℝ)/12 < p.r.hi/400 := by
    linarith only [show (1000:ℝ) ≤ p.r.hi by exact_mod_cast hb']
  let c : Cell := ⟨p.r.iz/16,p.r.iy/16,p.r.hi/400,1/64,by norm_num,hpos,
    div_le_div_of_nonneg_right (by exact_mod_cast hy) (by norm_num)⟩
  have hD' : (p.d:ℝ)*400 = 64*p.r.hi := by exact_mod_cast hD
  have hA' : (p.d:ℝ)*400 ≤ 64*p.r.lo + 800*p.step := by exact_mod_cast hA
  have hg : GridBox c p.z p.y p.d 1 := by
    refine ⟨hz,p.verified.low,?_,?_,?_,?_,by omega,hq⟩
    · simp [c,Packet.z]; ring
    · dsimp [c]
      linarith only [show (p.y:ℝ)+1=4*p.r.iy by exact_mod_cast hYpacket]
    · dsimp [c]; linarith only [hD']
    · dsimp [c]; norm_num
  have hw : ∃ D, D ≤ p.d ∧ p.enough D = true ∧
      Window c N D (p.step+3) (if p.c=24 then w24 else w30) := by
    have hp' : c.b ≤ (p.c:ℝ) := by
      dsimp [c];linarith only [show (p.r.hi:ℝ) ≤ p.c*400 by exact_mod_cast hc']
    have hwin : ∃ C T : ℕ, c.b ≤ C ∧
        Prices C (p.step+3) T (if p.c=24 then w24 else w30) := by
      rcases hc with he|he
      · exact ⟨24,32,by simpa [he] using hp',by simpa [Packet.step,he] using prices24⟩
      · exact ⟨30,33,by simpa [he] using hp',by simpa [Packet.step,he] using prices30⟩
    rcases le_total (p.d:ℝ) (64*log N + p.step) with h|h
    · exact ⟨p.d,le_rfl,h₁,by push_cast; linarith only [h],by linarith only [hD',hb],hwin⟩
    · refine ⟨p.d-p.step,by omega,h₂,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub hs] <;> push_cast <;> linarith only [h,hA',ha]
  obtain ⟨D,hD,hfit,hw⟩ := hw
  have hu := low_integral G hg hw hn hD hl p.verified hd hd' hsafe
  rw [←lowGram_integral] at hu
  have ht := frame_F3_gram105 row c (by exact hcut) hY.symm hB.symm
  rw [hB] at ht
  change row.F₃ ≤ (c.b*7+lowGram c N)/row.Bstar at ht
  have he : (p.minN:ℝ) ≤ N := by
    have hm'' : (p.minN:ℝ)*prec ≤ lower p.r.lo 400 := by exact_mod_cast hm'
    have hl' := hm''.trans (lower_le p.r.lo (by decide : 0 < (400:ℕ)))
    rw [Nat.cast_ofNat,mul_comm (p.minN:ℝ)] at hl'
    exact (le_of_mul_le_mul_left hl' prec_pos).trans
      ((le_log_iff_exp_le (by positivity : 0 < (N:ℝ))).mp ha)
  have hcost : 6*p.r.hi*(28*E^3+p.pay D*p.minN) ≤ 1600*p.minN*E*vbase p.r.iz*p.r.m :=
    of_decide_eq_true hfit
  have hw' := lowScaleFinal (b:=p.r.hi) (v:=vbase p.r.iz) (X:=p.pay D) (U:=p.r.m)
    (by positivity) (by exact_mod_cast hm) he E_pos
    (show 1 ≤ (score N:ℝ)/15 by rw [one_le_div (by norm_num)]; exact_mod_cast (score_range N).1)
    (by exact_mod_cast hcost)
  have hfin := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vbase_lower N hi) (Nat.cast_nonneg (α:=ℝ) N))
    (by norm_num : (0:ℝ) ≤ 6)) (by positivity : (0:ℝ) ≤ p.r.m/(E:ℝ))
  rw [mul_div_assoc _ (score N:ℝ) 15] at hfin
  refine ht.trans ?_
  apply (div_le_iff₀ row.positiveNorm).mpr
  rw [hNorm]
  exact (add_le_add le_rfl hu).trans (hw'.trans (hfin.trans_eq (by unfold E; ring)))


theorem row_low_reflected (G : GRH) {r : SignedReflection.Reciprocal.Micro.Row}
    (hr : r∈SignedReflection.Reciprocal.Micro.rows) (N : ℕ) (hn : 0<N)
    (ha : (r.lo:ℝ)/400≤log N) (hb : log N≤(r.hi:ℝ)/400)
    (row : Second.Rows.Cell N)
    (hcut : ∀ q : ℕ,q.Prime → row.Z<log q → (r.iz:ℝ)/16<log q)
    (hY : row.Y=(r.iy:ℝ)/16) (hB : row.b=(r.hi:ℝ)/400)
    (hNorm : row.Bstar=((N:ℝ)/6)*V N (exp ((r.iz:ℝ)/16))) :
    row.F₃ ≤ (r.m:ℝ)/10000000000 := by
  rw [←packet_rows] at hr
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hr
  subst r
  exact packet_low_reflected G p (List.all_eq_true.mp verified_all p hp) N hn ha hb row hcut hY hB hNorm

end
end Second.Early





