module

import ANNS.ChapterI.GermOrder

/-! ANNS I.9.2. Using the actual quotient inside U and mathlib's orders. -/

noncomputable section
open ANNS

open HolomorphicGerm Topology

variable {U : Set ℂ} (hU : IsOpen U) {c : ℂ} (hc : c ∈ U)

example : Stalk (hU.mem_nhds hc) ≃+* convergent := mini_exercise_9_2_i _

example (I : Ideal (Stalk (hU.mem_nhds hc))) :
    I = ⊥ ∨ ∃! n : ℕ, I = Ideal.span {mk (hU.mem_nhds hc) (coordinateSection hU hc) ^ n} :=
  mini_exercise_9_2_ii _ hU hc I

example : IsDiscreteValuationRing ↥convergent := inferInstance

example {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) :
    (taylor c (germ hf)).order = analyticOrderAt f c :=
  (order_taylor _).trans (order_germ hf)
