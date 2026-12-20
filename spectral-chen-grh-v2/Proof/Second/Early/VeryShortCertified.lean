import Second.Early.Cert02.G0
import Second.Early.Cert02.G1
import Second.Early.Cert02.G2
import Second.Early.Cert02.G3
import Second.Early.Cert02.G4
import Second.Early.Cert02.G5
import Second.Early.Cert02.G6
import Second.Early.Cert02.G7
import Second.Early.Cert02.G8
import Second.Early.Cert02.G9
import Second.Early.Cert02.G10
import Second.Early.Cert02.G11
import Second.Early.Cert02.G12
import Second.Early.Cert02.G13
import Second.Early.Cert02.G14
import Second.Early.Cert02.G15
import Second.Early.Cert02.G16
import Second.Early.Cert02.G17
import Second.Early.Cert02.G18
import Second.Early.Cert02.G19
import Second.Early.Cert02.G20
import Second.Early.Cert02.G21
import Second.Early.Cert02.G22
import Second.Early.Cert02.G23
import Second.Early.Cert02.G24
import Second.Early.Cert02.G25
import Second.Early.Cert02.G26
import Second.Early.Cert02.G27
namespace Second.Early
set_option maxRecDepth 32768
theorem checked02 : ∀ row∈rows02,checkActualRow02 row=true := by
  have h : rows02.all checkListRow02=true := by
    change (Cert02.G0.subset ++ Cert02.G1.subset ++ Cert02.G2.subset ++ Cert02.G3.subset ++ Cert02.G4.subset ++ Cert02.G5.subset ++ Cert02.G6.subset ++ Cert02.G7.subset ++ Cert02.G8.subset ++ Cert02.G9.subset ++ Cert02.G10.subset ++ Cert02.G11.subset ++ Cert02.G12.subset ++ Cert02.G13.subset ++ Cert02.G14.subset ++ Cert02.G15.subset ++ Cert02.G16.subset ++ Cert02.G17.subset ++ Cert02.G18.subset ++ Cert02.G19.subset ++ Cert02.G20.subset ++ Cert02.G21.subset ++ Cert02.G22.subset ++ Cert02.G23.subset ++ Cert02.G24.subset ++ Cert02.G25.subset ++ Cert02.G26.subset ++ Cert02.G27.subset).all checkListRow02=true
    simp only [List.all_append,Cert02.G0.checked,Cert02.G1.checked,Cert02.G2.checked,Cert02.G3.checked,Cert02.G4.checked,Cert02.G5.checked,Cert02.G6.checked,Cert02.G7.checked,Cert02.G8.checked,Cert02.G9.checked,Cert02.G10.checked,Cert02.G11.checked,Cert02.G12.checked,Cert02.G13.checked,Cert02.G14.checked,Cert02.G15.checked,Cert02.G16.checked,Cert02.G17.checked,Cert02.G18.checked,Cert02.G19.checked,Cert02.G20.checked,Cert02.G21.checked,Cert02.G22.checked,Cert02.G23.checked,Cert02.G24.checked,Cert02.G25.checked,Cert02.G26.checked,Cert02.G27.checked,Bool.true_and]
  intro row hr
  rw [←checkListRow02_eq]
  exact (List.all_eq_true.mp h) row hr
end Second.Early
