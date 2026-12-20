import Second.Early.LowAblationKernel

namespace Second.Early.LowAblation
open Finset SignedReflection.Reciprocal.Micro
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def qIndices : List ℕ := [1, 12, 29, 36, 48, 63, 67, 79]
def rIndices : List ℕ := [33, 35, 44, 7, 9, 55, 11, 12, 17, 18, 64, 20, 23, 24, 26, 71, 28, 29, 77, 103, 83, 39, 85, 86]
def qEntries : List (ℕ×ℕ) := [(1,909090910), (12,769230770), (29,588235295), (36,526315790), (48,434782609), (63,344827587), (67,322580646), (79,270270271)]
def rEntries : List (ℕ×ℕ) := [(33,104169493), (35,101012679), (44,87720987), (7,78740158), (9,76335878), (55,74075092), (11,72992701), (12,71942447), (17,67114094), (18,66225166), (64,64103223), (20,63694268), (23,61349694), (24,59880240), (26,57803469), (71,57471740), (28,55865922), (29,55248619), (77,52494886), (103,52418851), (83,47619319), (39,47393365), (85,46296546), (86,45352408)]

theorem qEntries_read : qEntries=qIndices.map (fun i=>(i,raw (152+i))) := by decide +kernel

theorem rEntries_read : rEntries=rIndices.map (fun i=>(i,raw (303+i))) := by decide +kernel

def pairCost (k : ℕ) : ℕ :=
  (qEntries.map (fun a=>(rEntries.map (fun b=>
    a.2*b.2*lane32 w24 (146-a.1-b.1-k))).sum)).sum

end Second.Early.LowAblation
