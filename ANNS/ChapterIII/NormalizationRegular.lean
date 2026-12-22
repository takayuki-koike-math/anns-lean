module

public import ANNS.ChapterIII.NormalizationSheaf
public import ANNS.ChapterIII.OkaModelComparison
public import ANNS.ChapterIII.NonreducedSingular
public import Oka.NormalizeRegularPatch

/-! # ANNS III.2.167. Comparing the intrinsic regular loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter
open Coherence
open Oka.Grauert.Normalize
open scoped Topology
variable {R T : LocRingSpC} {x : R.space} {U V : Opens R.space}

open Oka Oka.Grauert
variable (h : IsComplexSpace R) (r : Reduced R)

theorem of_smooth (a : NonSingularAt R x) : x ∈ locus h r := by
  obtain ⟨n,u⟩ := a
  obtain ⟨P,_⟩ := u.patch
  let j : OpenLift.image P.i → ComplexTangent.H P.dim :=
    Subtype.val ∘ ReducedFunctions.inverse P.i
  have pr : Stein.Presentation (Grauert.onOpen (modelFunctions h r) (OpenLift.image P.i)) j :=
    Chart.presentation (ReducedFunctions.open_chart P.i h r (OkaSpace.euclidean P.V))
      (OkaSpace.euclidean_presentation P.V)
  have opn : IsOpenMap j :=
    P.V.isOpen.isOpenMap_subtypeVal.comp (ReducedFunctions.inverse P.i).isOpenMap
  obtain ⟨a,b,m⟩ := model_of_presentation (p := x) (U := OpenLift.image P.i) ⟨P.center,P.atCenter⟩ pr
  exact m.reg_iff.mpr ⟨m.atPoint.mem,id,analyticAt_id,
    (opn.isOpen_range.eventually_mem m.atPoint.mem).mono fun _ hy ↦ ⟨hy,fun _ ↦ rfl⟩⟩

theorem to_smooth (a : x ∈ locus h r) : NonSingularAt R x := by
  obtain ⟨D,hx,_,n,⟨p⟩⟩ := patch_inside a (show x ∈ (⊤ : Opens R.space) from trivial)
  let Z := AnalyticSpace.OpenPart.space (X := OkaSpace.reduced h r) D
  have aZ : IsIso (AnalyticSpace.redMap Z) := OkaSpace.native_identity h r D
  exact ⟨n,D,⟨Set.range p.t,p.opened.isOpen_range⟩,hx,
    ⟨OkaSpace.toDomain (X := Z) p.t p.model p.opened⟩⟩

theorem regular_iff : x ∈ locus h r ↔ NonSingularAt R x :=
  ⟨to_smooth h r,of_smooth h r⟩

theorem regular_eq : locus h r = Reduction.regular R :=
  Set.ext fun _ ↦ regular_iff h r

theorem regular_domain (U : Opens R.space) :
    (U : Set R.space) ∩ locus h r = (U : Set R.space) ∩ Reduction.regular R := by
  rw [regular_eq h r]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

