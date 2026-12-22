module

public import ANNS.ChapterIII.FiberPatchHull
public import ANNS.ChapterIII.FiberClassCriterion
public import ANNS.ChapterIII.GrauertLeray

/-! # ANNS III.2.205–209. A framed patch over a Stein open set is Stein; consequently the cover is Leray. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2590000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
open Kazama.Suspension ANNS.ChapterIII.Coherence
variable (h : P.IsUnitaryFlat) (r : Radial A) (p : Represents P a)

variable [T2Space X] [SecondCountableTopology X]
include h r

include u p in
theorem patch_stein (s : SteinSpace (baseOpen P i)) : SteinSpace (patchOpen P A i) := by
  refine ⟨?_,patch_separates P u h r p s.2⟩
  intro K k
  let H := HolomorphicHull (patchOpen P A i) K
  let F := fiberPoint P u A i
  let E := patchEquiv P u h r p i
  let L := HolomorphicHull (baseOpen P i) (basePoint P A i '' K)
  have kl : IsCompact L := s.1 _ (k.image (basePoint_continuous P A i))
  obtain ⟨kc,j⟩ := fiber_hull P u h r p (i := i) k
  let C := closure (F '' H)
  let f : C → ↥A := fun y => ⟨y.val,j y.property⟩
  have cf : Continuous f := continuous_subtypeVal.subtype_mk _
  let _ : CompactSpace ↥C := isCompact_iff_compactSpace.mp kc
  have d := kl.prod (isCompact_range cf)
  refine (d.image E.symm.continuous).of_isClosed_subset
    (hull_isClosed (Contraction.open_complex (complex P) _) K) ?_
  intro z hz
  exact ⟨E z,⟨base_hull P z hz,
    ⟨⟨F z,subset_closure ⟨z,hz,rfl⟩⟩,rfl⟩⟩,E.symm_apply_apply z⟩

theorem leray (s : ∀ i, SteinSpace (baseOpen P i)) : Leray P A := by
  obtain ⟨a,p⟩ := represents h
  exact Bumping.on_union (X := OkaSpace.analytic (complex P)) (M := Scalar.unitSheaf P.total)
    (OkaSpace.analytic (complex P)).coherent
    (fun i => Bump.stein_on_open (complex P) (patch_stein P 0 h r p (s i)))

end ANNS.ChapterIII.FiberExpansion.Line
