module

public import ANNS.ChapterIII.NormalizationMap
public import Oka.NormalizeNormalChart
public import Oka.NormalizeExceptional

/-! # ANNS III.2.167. The actual restricted morphism is invertible over the normal locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000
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

open Oka.Grauert.AnalyticSpace
open LocRingSpC (inclusion)

def normalLocus : Opens R.space :=
  ⟨{x | NormalPoint R x},by
    let := h.hausdorff
    let := h.countable
    let := remark_2_30 h
    have e : {x | NormalPoint R x} = {x | NormalAt (modelFunctions h r) x} :=
      Set.ext fun x ↦ normal_point_iff h r x
    rw [e]
    exact normal_open (modelAtlas h r)⟩

abbrev preimage (U : Opens R.space) : Opens (space h r).space :=
  (Opens.map (ν h r).val.base).obj U

/-- Restriction of the canonical projection with codomain restricted to U. -/
def restricted (U : Opens R.space) :
    OpenPart.space (X := source h r) (preimage h r U) ⟶
      OpenPart.space (X := OkaSpace.reduced h r) U :=
  OpenPart.lift U (OpenPart.inclusion (preimage h r U) ≫ arrow h r) (fun w ↦ w.property)

theorem restricted_iso (n : ∀ x ∈ U, NormalPoint R x) : IsIso (restricted h r U) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let := second (modelAtlas h r)
  have a : IsIso (redMap (OpenPart.space (X := source h r) (preimage h r U))) :=
    OkaSpace.open_identity (atlas (modelAtlas h r)) (above (modelFunctions h r) U)
  have b := OkaSpace.native_identity h r U
  have k : ∀ x ∈ U, NormalAt (modelFunctions h r) x :=
    fun x hx ↦ (normal_point_iff h r x).mp (n x hx)
  let e := normalEquiv (modelAtlas h r) k
  have t (w : above (modelFunctions h r) U) : (restricted h r U).base w = e w :=
    OpenPart.lift_base (X := OkaSpace.reduced h r)
      (Y := OpenPart.space (X := source h r) (preimage h r U)) U
      (OpenPart.inclusion (preimage h r U) ≫ arrow h r) (fun z ↦ z.property) w
  apply OkaSpace.iso_base (f := restricted h r U) (normalInverse (modelAtlas h r) k)
  · intro w
    exact (congrArg e.symm (t w)).trans (e.symm_apply_apply w)
  · intro x
    exact (t (e.symm x)).trans (e.apply_symm_apply x)

/-- A relative isomorphism, with equality as morphisms of locally ringed spaces. -/
theorem over_open (n : ∀ x ∈ U, NormalPoint R x) :
    ∃ e : (space h r).restrict (preimage h r U) ≅ R.restrict U,
      e.hom ≫ inclusion R U = inclusion (space h r) (preimage h r U) ≫ ν h r := by
  let := restricted_iso h r n
  refine ⟨OkaSpace.functor.mapIso (asIso (restricted h r U)),?_⟩
  exact congrArg OkaSpace.map
    (OpenPart.lift_comp (X := OkaSpace.reduced h r) (Y := OpenPart.space (X := source h r)
      (preimage h r U)) U (OpenPart.inclusion (preimage h r U) ≫ arrow h r)
        (fun w ↦ w.property))

theorem over_normal :
    ∃ e : (space h r).restrict (preimage h r (normalLocus h r)) ≅ R.restrict (normalLocus h r),
      e.hom ≫ inclusion R (normalLocus h r) =
        inclusion (space h r) (preimage h r (normalLocus h r)) ≫ ν h r :=
  over_open h r (U := normalLocus h r) (fun _ hx ↦ hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

