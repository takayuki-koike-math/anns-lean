import ANNSUedaBridge.FormalBundleIff
open Set TopologicalSpace CategoryTheory
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open ANNS.ChapterIV.JetTopology.FormalPrinciple
open Exceptional Contraction Exhaustion Plurisubharmonic.Space
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {I : Type} {J : DefiningIdeal L.object} {W : Opens X}
    {M : Bundle.Sheaf L W} {P : Transition L I}

example (x : X) (k : x ∈ W) (m : Modules.Invertible M) :
    Bundle.TrivialNear M {x} := Bundle.example_6_4 m k

example (x : X) (p : P.Covers {x}) : P.TrivialNear {x} := P.at_point p

example (T : P.Section J.support) : P.Completed J := T.complete

example (u : Bundle.TrivialNear M J.support) (b : Descent.Framing M) :
    Nonempty ((Bundle.transition b).Completed J) := Bundle.complete_of_trivial b u

variable [T2Space X] [SecondCountableTopology X]
    (s : StronglyOneConvex (example_2_31_i L.manifold)) (z : J.support = compactLocus L.object)
    (c : J.support ⊆ (W : Set X))
include s z

example : Transition.FPLB J := Transition.theorem_6_15 s z

example (h : P.Covers J.support) (F : P.Completed J) :
    P.TrivialNear J.support := Transition.analytic_frame s z h F

example (h : P.Covers J.support) :
    P.TrivialNear J.support ↔ Nonempty (P.Completed J) :=
  Transition.trivial_iff (Transition.theorem_6_15 s z) h

include c
example (f : Bundle.FormallyTrivial M J) : Bundle.TrivialNear M J.support :=
  Bundle.theorem_6_15 s z c f

example (m : Modules.Invertible M) : Bundle.TrivialNear M J.support ↔ Bundle.FormallyTrivial M J :=
  Bundle.analytic_iff_formal s z c m

example (b b' : Descent.Framing M) : Nonempty ((Bundle.transition b).Completed J) ↔
    Nonempty ((Bundle.transition b').Completed J) := Bundle.independent b b' s z c

end

#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.power_mem
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.killed_smul
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.killed
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Ring
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.domain
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_at
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.value_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_congr
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.good_mul
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.good_sub
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.good_div
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_one
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_mul
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_sub
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_div_mul
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.germ_unit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.good_exp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.good_log
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.good_log_one
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.exp_congruence
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.off_support
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.solve
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.vanishes_on_support
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.power_restrict
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.pull_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.fromFunction
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.fromFunction_pt
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.fromFunction_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.function_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Covers
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.TrivialNear
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.self
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.on_patch
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.at_point
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.trivial_on_opens
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Q
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.proj
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Frame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.down
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.down_proj
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.FPLB
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.residue
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.residue_proj
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.residue_down
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Frame.eval
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Frame.nonzero
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Frame.ratio
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.eval_eq
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Frame.near
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Frame.finite
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio_at
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio_good
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio_ne
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio_one
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio_law
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.ratio_order
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.small
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.near_one
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.logarithm
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.log_hol
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.log_zero
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.exp_log
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.log_law
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Lift.res
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Normalization
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.normalize
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Normalization.region
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Normalization.contains
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Normalization.edge
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Normalization.regular
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Normalization.relation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.same_value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.correct
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.log
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.regular
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.zero
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.exp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.residual
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.residual_hol
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.exp_residual
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Correction.residual_mem
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.inside
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.exterior
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.total
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.patches
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.part
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.edges
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.cocycle
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.b0
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.correction
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.vertex_value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.err
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.err_good
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.err_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.residual
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.err_eval
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.primitive
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.Potential
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.scalar
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.scalar_good
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.scalar_at
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.scalar_difference
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.contained
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.frame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.frame_hol
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.frame_relation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Window.trivial
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.trivial_of_completion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.theorem_6_15
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.analytic_frame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Space
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Sheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.showSec
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.showSec_pt
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.showSec_good
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.coeff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.coeff_pt
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.chart
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.overlap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.transition
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.covers
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.cover
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.section_ext
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.glue
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.app
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.lin
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.natural
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.hom
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.comp_eq
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.OverMap.iso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Scale.coord
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Scale.coord_apply
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Scale.maps
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Scale.bijective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Scale.frame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.inside
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.good_one
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.unit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.unit_pt
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.unit_res
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.refine_le
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.scalar_match
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.frame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.TrivialNear
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.trivial_of_transition
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.FormallyTrivial
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.invertible_of_formal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.trivial_of_completion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.example_6_4
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.theorem_6_15
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Section
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Section.jet
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Section.complete
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Refinement.express
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Refinement.formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Refinement.valid
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.to_section
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.to_completion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.trivial_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.enlarge
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.sectionOf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.complete_of_trivial
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.complete_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.formal_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.analytic_iff_formal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.independent
