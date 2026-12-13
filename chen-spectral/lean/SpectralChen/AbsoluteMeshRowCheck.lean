import SpectralChen.AbsoluteMeshRowLines
namespace SpectralChen.Absolute.Mesh

private def seq : List ℤ := [
  159875447, 512198206, 928665321,
  1406150012, 1949520719, 2565415462,
  3039490888, 3339434329, 3654139408,
  3931247142, 4180679746, 4458458502,
  4678283328, 4840625920, 5030520575,
  5248482379, 5495154237, 5770632134,
  6074022074, 6392593713, 6691212811,
  6933977407, 7079819664, 7077031963,
  6885952443, 6580957118, 6264294571,
  5930332222, 5573456510, 5187500795,
  4761386081, 4275141865, 3696008005,
  2973780136, 2024627630, 441929188,
  0, 0, 0,
  0, 0, 0,
  0, 0, 0,
  0, 0, 0,
  0, 0, 0,
  0, 0, 0,
  0, 0, 0,
  0, 0, 0]

theorem row_check : sum60 rowScore = 156032997951 := by
  have h : ∀ i : Fin 60, line rowScore i.val = seq.getD i.val 0 := by
    intro i
    fin_cases i
    · exact rowLine0
    · exact rowLine1
    · exact rowLine2
    · exact rowLine3
    · exact rowLine4
    · exact rowLine5
    · exact rowLine6
    · exact rowLine7
    · exact rowLine8
    · exact rowLine9
    · exact rowLine10
    · exact rowLine11
    · exact rowLine12
    · exact rowLine13
    · exact rowLine14
    · exact rowLine15
    · exact rowLine16
    · exact rowLine17
    · exact rowLine18
    · exact rowLine19
    · exact rowLine20
    · exact rowLine21
    · exact rowLine22
    · exact rowLine23
    · exact rowLine24
    · exact rowLine25
    · exact rowLine26
    · exact rowLine27
    · exact rowLine28
    · exact rowLine29
    · exact rowLine30
    · exact rowLine31
    · exact rowLine32
    · exact rowLine33
    · exact rowLine34
    · exact rowLine35
    · exact rowLine36
    · exact rowLine37
    · exact rowLine38
    · exact rowLine39
    · exact rowLine40
    · exact rowLine41
    · exact rowLine42
    · exact rowLine43
    · exact rowLine44
    · exact rowLine45
    · exact rowLine46
    · exact rowLine47
    · exact rowLine48
    · exact rowLine49
    · exact rowLine50
    · exact rowLine51
    · exact rowLine52
    · exact rowLine53
    · exact rowLine54
    · exact rowLine55
    · exact rowLine56
    · exact rowLine57
    · exact rowLine58
    · exact rowLine59
  have he : sum60 rowScore = seq.sum := by
    unfold sum60 Endpoint.Dual.row
    apply congrArg List.sum
    trans (List.range 60).map (fun i => seq.getD i 0)
    · exact List.map_congr_left (fun i hi => h ⟨i,List.mem_range.mp hi⟩)
    decide +kernel
  rw [he]
  decide +kernel

end SpectralChen.Absolute.Mesh

