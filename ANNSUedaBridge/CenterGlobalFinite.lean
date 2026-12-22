module

public import ANNSUedaBridge.CenterCartanSections
public import ANNSUedaBridge.CenterReducedFinite

/-! # ANNS IV.6.13. Finiteness and rigidity of functions on the reduced center. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Grauert Oka.Stein Oka.Grauert.Serre
open ANNS.ChapterIV.GermCohomology Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

open Line.GlobalJet

theorem finite_functions [T2Space X] (A : Cover C J Ω) (hc : IsCompact C) :
    FiniteDimensional ℂ (Space C 0) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := second_countable hc
  let a := atlas A hc
  refine Coeff.Scalar.finiteSections a (structureModule C) a.coherent (N := Space C 0)
    (AddMonoidHom.id _) (fun _ _ e => e) ?_
  intro z x
  have e := scalar_eq a z
  change z • x = (mult (structureModule C) (show Space C 0 from a.scalars z)).hom.app
    (Opposite.op ⊤) x
  rw [e]
  rfl

/-- The rigidity used in (306) follows from Cartan-Serre for any compact center
admitting the indicated local equations. -/
theorem rigid [T2Space X] (A : Cover C J Ω) (hc : IsCompact C) :
    Rigid C := rigid_of_finite (finite_functions A hc)

end Center

end
end ANNS.ChapterIV.SmoothCurve
