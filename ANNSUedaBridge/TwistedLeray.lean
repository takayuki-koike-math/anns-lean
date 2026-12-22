module

public import ANNSUedaBridge.TwistedClasses
public import ANNS.ChapterIII.CoherentCechFiniteness

/-! # ANNS IV.3.7. Leray and finiteness for the actual coefficient sheaves -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
namespace PolynomialLift

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))
variable {W : Opens X} {i j k : I} {s : I → X → ℂ} {l m : I → I → X → ℂ}
open Coherence ANNS.NonnegativeCohomology
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert.AnalyticSpace

variable (h : Modules.Invertible M)

variable [T2Space X] [SecondCountableTopology X]
local notation "S₀" => Line.baseSpace (B := B)

include h in
theorem coherent : Coherence.Coherent M :=
  coherent_of_finite_locally_free (S := B.object.space.toRingedSpace) (S₀).coherent h.finite

abbrev models (h : Modules.Invertible M) :
    SectionTopology.Cech.Models (X := Scalar.smooth B S₀) M :=
  ⟨(coherent_iff_oka M).mp (coherent B h)⟩

include h in
theorem leray (hu : iSup U = ⊤) (k : ∀ i,SteinSpace (B.object.restrict (U i))) :
    OrderedCech.Leray (CechOne.ab M) U := by
  exact Bumping.leray (X := OkaSpace.analytic S₀) (M := M)
    ((coherent_iff_oka M).mp (coherent B h)) (fun i => Bump.stein_on_open S₀ (k i)) hu

include h in
theorem finite [CompactSpace X] : FiniteDimensional ℂ (Serre.Group B M 1) := by
  let _ : CompactSpace B.object.space := inferInstanceAs (CompactSpace X)
  exact (CoherentCech.locally_free_finite S₀ h.finite 1).1

end PolynomialLift
end
end ANNS.ChapterIV.JetTopology
