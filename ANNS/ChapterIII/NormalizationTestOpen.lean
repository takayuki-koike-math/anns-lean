module

public import ANNS.ChapterIII.OkaModelValues
public import Oka.NormalizeModificationLocus
public import Oka.NormalizeInverseGerms
public import Oka.SteinFactorBasis

/-! # III.2.167. Recognizing an explicit normalization over the normal locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter
open Coherence
open Oka.Grauert.Normalize
open scoped Topology
variable {R T : LocRingSpC} {x : R.space} {U V : Opens R.space}
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {B₀ : Type} [TopologicalSpace B₀] [T2Space B₀] [LocallyCompactSpace B₀]
  [SecondCountableTopology B₀] {B : Oka.Stein.Functions B₀} {j : TopCat.of B₀ ⟶ TopCat.of R.space}
variable (h : IsComplexSpace R) (r : Reduced R) (b : Grauert.Atlas B)
variable (u : Grauert.Map B (modelFunctions h r) j)
variable (n : Oka.Grauert.Normalize.IsNormalization u)

abbrev modelArrow := OkaSpace.fromModel h r b u
abbrev explicitMap := OkaSpace.map (modelArrow h r b u)

def aboveOpen (U : Opens R.space) :
    OpenPart.space (X := ofReduced b) (Oka.Transfer.pre j U) ⟶
      OpenPart.space (X := OkaSpace.reduced h r) U :=
  OpenPart.lift U (OpenPart.inclusion (X := ofReduced b) (Oka.Transfer.pre j U) ≫ modelArrow h r b u)
    (fun w ↦ w.property)

include n in
theorem explicit_iso (s : ∀ x ∈ U, NormalPoint R x) :
    IsIso (aboveOpen h r b u U) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  have a : IsIso (redMap (OpenPart.space (X := ofReduced b) (Oka.Transfer.pre j U))) :=
    OkaSpace.open_identity b (Oka.Transfer.pre j U)
  have d := OkaSpace.native_identity h r U
  have k : ∀ x ∈ U, NormalAt (modelFunctions h r) x :=
    fun x hx ↦ (normal_point_iff h r x).mp (s x hx)
  have co := n.modification.chart k (fun x _ ↦ n.finite.finite x)
  have p : Function.Surjective (Locality.part j U) := by
    intro x
    obtain ⟨y,hy⟩ := n.onto x.val
    exact ⟨⟨y,show j y ∈ U by rw [hy]; exact x.property⟩,Subtype.ext hy⟩
  let e := (Equiv.ofBijective _ ⟨co.emb.injective,p⟩).toHomeomorphOfContinuousOpen
    co.emb.continuous co.emb.isOpenMap
  have t (w : Oka.Transfer.pre j U) : (aboveOpen h r b u U).base w = e w :=
    OpenPart.lift_base (X := OkaSpace.reduced h r)
      (Y := OpenPart.space (X := ofReduced b) (Oka.Transfer.pre j U)) U
      (OpenPart.inclusion (X := ofReduced b) (Oka.Transfer.pre j U) ≫ modelArrow h r b u) (fun z ↦ z.property) w
  have invmap : Grauert.Map (onOpen (modelFunctions h r) U)
      (onOpen B (Oka.Transfer.pre j U)) (SteinFactor.hom e.symm) := by
    apply ofHol
    intro x f hx
    exact chart_pull (k := SteinFactor.hom e.symm)
      (SteinFactor.chart_inverse (e := e) co) hx
  apply OkaSpace.iso_base (f := aboveOpen h r b u U) invmap
  · intro w
    exact (congrArg e.symm (t w)).trans (e.symm_apply_apply w)
  · intro x
    exact (t (e.symm x)).trans (e.apply_symm_apply x)

include n in
theorem explicit_over_normal :
    IsomorphismOver (explicitMap h r b u) (normalLocus h r) := by
  let D := normalLocus h r
  let i := explicit_iso h r b u n (U := D) (fun _ hx ↦ hx)
  refine ⟨OkaSpace.functor.mapIso (asIso (aboveOpen h r b u D)),?_⟩
  exact congrArg OkaSpace.map
    (OpenPart.lift_comp (X := OkaSpace.reduced h r) (Y := OpenPart.space (X := ofReduced b)
      (Oka.Transfer.pre j D)) D (OpenPart.inclusion (X := ofReduced b) (Oka.Transfer.pre j D) ≫
        modelArrow h r b u) (fun w ↦ w.property))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization
