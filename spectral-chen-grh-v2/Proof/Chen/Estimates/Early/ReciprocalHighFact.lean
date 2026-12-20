import Chen.Estimates.Early.ReciprocalHighCore
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real SpectralChen.Intervals.Rows SignedReflection.Targets
open Ordered (Cell)
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

private def hrows0 := (Ordered.Micro.current.drop 0).take 2
private theorem rowsOK0 : hrows0.all highOK = true := by decide +kernel

private def hrows1 := (Ordered.Micro.current.drop 2).take 2
private theorem rowsOK1 : hrows1.all highOK = true := by decide +kernel

private def hrows2 := (Ordered.Micro.current.drop 4).take 2
private theorem rowsOK2 : hrows2.all highOK = true := by decide +kernel

private def hrows3 := (Ordered.Micro.current.drop 6).take 2
private theorem rowsOK3 : hrows3.all highOK = true := by decide +kernel

private def hrows4 := (Ordered.Micro.current.drop 8).take 2
private theorem rowsOK4 : hrows4.all highOK = true := by decide +kernel

private def hrows5 := (Ordered.Micro.current.drop 10).take 2
private theorem rowsOK5 : hrows5.all highOK = true := by decide +kernel

private def hrows6 := (Ordered.Micro.current.drop 12).take 2
private theorem rowsOK6 : hrows6.all highOK = true := by decide +kernel

private def hrows7 := (Ordered.Micro.current.drop 14).take 2
private theorem rowsOK7 : hrows7.all highOK = true := by decide +kernel

private def hrows8 := (Ordered.Micro.current.drop 16).take 2
private theorem rowsOK8 : hrows8.all highOK = true := by decide +kernel

private def hrows9 := (Ordered.Micro.current.drop 18).take 2
private theorem rowsOK9 : hrows9.all highOK = true := by decide +kernel

private def hrows10 := (Ordered.Micro.current.drop 20).take 2
private theorem rowsOK10 : hrows10.all highOK = true := by decide +kernel

private def hrows11 := (Ordered.Micro.current.drop 22).take 2
private theorem rowsOK11 : hrows11.all highOK = true := by decide +kernel

private def hrows12 := (Ordered.Micro.current.drop 24).take 2
private theorem rowsOK12 : hrows12.all highOK = true := by decide +kernel

private def hrows13 := (Ordered.Micro.current.drop 26).take 2
private theorem rowsOK13 : hrows13.all highOK = true := by decide +kernel

private def hrows14 := (Ordered.Micro.current.drop 28).take 2
private theorem rowsOK14 : hrows14.all highOK = true := by decide +kernel

private def hrows15 := (Ordered.Micro.current.drop 30).take 2
private theorem rowsOK15 : hrows15.all highOK = true := by decide +kernel

private def hrows16 := (Ordered.Micro.current.drop 32).take 2
private theorem rowsOK16 : hrows16.all highOK = true := by decide +kernel

private def hrows17 := (Ordered.Micro.current.drop 34).take 2
private theorem rowsOK17 : hrows17.all highOK = true := by decide +kernel

private def hrows18 := (Ordered.Micro.current.drop 36).take 2
private theorem rowsOK18 : hrows18.all highOK = true := by decide +kernel

private def hrows19 := (Ordered.Micro.current.drop 38).take 2
private theorem rowsOK19 : hrows19.all highOK = true := by decide +kernel

private def hrows20 := (Ordered.Micro.current.drop 40).take 2
private theorem rowsOK20 : hrows20.all highOK = true := by decide +kernel

private def hrows21 := (Ordered.Micro.current.drop 42).take 2
private theorem rowsOK21 : hrows21.all highOK = true := by decide +kernel

private def hrows22 := (Ordered.Micro.current.drop 44).take 2
private theorem rowsOK22 : hrows22.all highOK = true := by decide +kernel

private def hrows23 := (Ordered.Micro.current.drop 46).take 2
private theorem rowsOK23 : hrows23.all highOK = true := by decide +kernel

private def hrows24 := (Ordered.Micro.current.drop 48).take 2
private theorem rowsOK24 : hrows24.all highOK = true := by decide +kernel

private def hrows25 := (Ordered.Micro.current.drop 50).take 2
private theorem rowsOK25 : hrows25.all highOK = true := by decide +kernel

private def hrows26 := (Ordered.Micro.current.drop 52).take 2
private theorem rowsOK26 : hrows26.all highOK = true := by decide +kernel

private def hrows27 := (Ordered.Micro.current.drop 54).take 2
private theorem rowsOK27 : hrows27.all highOK = true := by decide +kernel

private def hrows28 := (Ordered.Micro.current.drop 56).take 2
private theorem rowsOK28 : hrows28.all highOK = true := by decide +kernel

private def hrows29 := (Ordered.Micro.current.drop 58).take 2
private theorem rowsOK29 : hrows29.all highOK = true := by decide +kernel

private def hrows30 := (Ordered.Micro.current.drop 60).take 2
private theorem rowsOK30 : hrows30.all highOK = true := by decide +kernel

private def hrows31 := (Ordered.Micro.current.drop 62).take 2
private theorem rowsOK31 : hrows31.all highOK = true := by decide +kernel

private def hrows32 := (Ordered.Micro.current.drop 64).take 2
private theorem rowsOK32 : hrows32.all highOK = true := by decide +kernel

private def hrows33 := (Ordered.Micro.current.drop 66).take 2
private theorem rowsOK33 : hrows33.all highOK = true := by decide +kernel

private def hrows34 := (Ordered.Micro.current.drop 68).take 2
private theorem rowsOK34 : hrows34.all highOK = true := by decide +kernel

private def hrows35 := (Ordered.Micro.current.drop 70).take 2
private theorem rowsOK35 : hrows35.all highOK = true := by decide +kernel

private def hrows36 := (Ordered.Micro.current.drop 72).take 2
private theorem rowsOK36 : hrows36.all highOK = true := by decide +kernel

private def hrows37 := (Ordered.Micro.current.drop 74).take 2
private theorem rowsOK37 : hrows37.all highOK = true := by decide +kernel

private def hrows38 := (Ordered.Micro.current.drop 76).take 2
private theorem rowsOK38 : hrows38.all highOK = true := by decide +kernel

private def hrows39 := (Ordered.Micro.current.drop 78).take 2
private theorem rowsOK39 : hrows39.all highOK = true := by decide +kernel

private def hrows40 := (Ordered.Micro.current.drop 80).take 2
private theorem rowsOK40 : hrows40.all highOK = true := by decide +kernel

private def hrows41 := (Ordered.Micro.current.drop 82).take 2
private theorem rowsOK41 : hrows41.all highOK = true := by decide +kernel

private def hrows42 := (Ordered.Micro.current.drop 84).take 2
private theorem rowsOK42 : hrows42.all highOK = true := by decide +kernel

private def hrows43 := (Ordered.Micro.current.drop 86).take 2
private theorem rowsOK43 : hrows43.all highOK = true := by decide +kernel

private def hrows44 := (Ordered.Micro.current.drop 88).take 2
private theorem rowsOK44 : hrows44.all highOK = true := by decide +kernel

private def hrows45 := (Ordered.Micro.current.drop 90).take 2
private theorem rowsOK45 : hrows45.all highOK = true := by decide +kernel

private def hrows46 := (Ordered.Micro.current.drop 92).take 2
private theorem rowsOK46 : hrows46.all highOK = true := by decide +kernel

private def hrows47 := (Ordered.Micro.current.drop 94).take 2
private theorem rowsOK47 : hrows47.all highOK = true := by decide +kernel

private def hrows48 := (Ordered.Micro.current.drop 96).take 2
private theorem rowsOK48 : hrows48.all highOK = true := by decide +kernel

private def hrows49 := (Ordered.Micro.current.drop 98).take 2
private theorem rowsOK49 : hrows49.all highOK = true := by decide +kernel

private def hrows50 := (Ordered.Micro.current.drop 100).take 2
private theorem rowsOK50 : hrows50.all highOK = true := by decide +kernel

private def hrows51 := (Ordered.Micro.current.drop 102).take 2
private theorem rowsOK51 : hrows51.all highOK = true := by decide +kernel

private def hrows52 := (Ordered.Micro.current.drop 104).take 2
private theorem rowsOK52 : hrows52.all highOK = true := by decide +kernel

theorem high_all : Ordered.Micro.current.all highOK = true := by
  have hu : Ordered.Micro.current = hrows0 ++
      hrows1 ++
      hrows2 ++
      hrows3 ++
      hrows4 ++
      hrows5 ++
      hrows6 ++
      hrows7 ++
      hrows8 ++
      hrows9 ++
      hrows10 ++
      hrows11 ++
      hrows12 ++
      hrows13 ++
      hrows14 ++
      hrows15 ++
      hrows16 ++
      hrows17 ++
      hrows18 ++
      hrows19 ++
      hrows20 ++
      hrows21 ++
      hrows22 ++
      hrows23 ++
      hrows24 ++
      hrows25 ++
      hrows26 ++
      hrows27 ++
      hrows28 ++
      hrows29 ++
      hrows30 ++
      hrows31 ++
      hrows32 ++
      hrows33 ++
      hrows34 ++
      hrows35 ++
      hrows36 ++
      hrows37 ++
      hrows38 ++
      hrows39 ++
      hrows40 ++
      hrows41 ++
      hrows42 ++
      hrows43 ++
      hrows44 ++
      hrows45 ++
      hrows46 ++
      hrows47 ++
      hrows48 ++
      hrows49 ++
      hrows50 ++
      hrows51 ++
      hrows52 := by rfl
  rw [hu]
  simp only [List.all_append,Bool.true_and,rowsOK0,rowsOK1,rowsOK2,rowsOK3,rowsOK4,rowsOK5,rowsOK6,rowsOK7,rowsOK8,rowsOK9,rowsOK10,rowsOK11,rowsOK12,rowsOK13,rowsOK14,rowsOK15,rowsOK16,rowsOK17,rowsOK18,rowsOK19,rowsOK20,rowsOK21,rowsOK22,rowsOK23,rowsOK24,rowsOK25,rowsOK26,rowsOK27,rowsOK28,rowsOK29,rowsOK30,rowsOK31,rowsOK32,rowsOK33,rowsOK34,rowsOK35,rowsOK36,rowsOK37,rowsOK38,rowsOK39,rowsOK40,rowsOK41,rowsOK42,rowsOK43,rowsOK44,rowsOK45,rowsOK46,rowsOK47,rowsOK48,rowsOK49,rowsOK50,rowsOK51,rowsOK52]


theorem high_cost (G : GRH) {p : Ordered.Lower.Row} {c : Ordered.Cell}
    (hp : p ∈ Ordered.Micro.current) (hm : Ordered.Micro.Matches c p)
    (N : ℕ) (hn : 0 < N) (ha : (p.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.hi:ℝ)/400) :
    c.L N (fun _ => 1) ≤ (N:ℝ)/6 * ((highM p:ℝ)/2^52) := by
  exact high_row G (List.all_eq_true.mp high_all p hp) hm N hn ha hb
#print axioms high_cost
end SignedReflection.Reciprocal.Micro
