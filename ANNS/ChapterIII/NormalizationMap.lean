module

public import ANNS.ChapterIII.NormalizationSheaf
public import ANNS.ChapterIII.NormalizationLocal
public import ANNS.ChapterIII.OkaReducedOpen
public import ANNS.ChapterIII.FiniteHolomorphicMap
public import ANNS.ChapterIII.ThickMorphism

/-! # ANNS III.2.167. The normalization as a morphism of locally ringed spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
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

/-- The actual space of branches; no embedding dimension is fixed globally. -/
def source : AnalyticSpace := by
  letI := h.hausdorff
  letI := h.countable
  letI := remark_2_30 h
  letI := second (modelAtlas h r)
  exact AnalyticSpace.ofReduced (atlas (modelAtlas h r))

def arrow : source h r ⟶ OkaSpace.reduced h r := by
  letI := h.hausdorff
  letI := h.countable
  letI := remark_2_30 h
  letI := second (modelAtlas h r)
  exact OkaSpace.fromModel h r (atlas (modelAtlas h r)) (projectionMap (modelFunctions h r))

abbrev space := OkaSpace.object (source h r)

def ν : space h r ⟶ R := OkaSpace.map (arrow h r)

theorem finite_map : ComplexGeometry.Atlas.Ramification.FiniteMap (ν h r) :=
  ⟨proper (modelFunctions h r),finite (modelAtlas h r)⟩

theorem surjective : Function.Surjective (ν h r).val.base := onto (modelAtlas h r)

theorem normal_space : NormalSpace (space h r) := by
  let := h.hausdorff
  let := remark_2_30 h
  intro w
  let e : LocalRing (space h r) w ≃+* (source h r).LocalRing w := OkaSpace.atStalk (source h r) w
  let : CommRing ((source h r).LocalRing w) := AnalyticSpace.localComm (source h r) w
  exact normal_transport e.symm (normalized_domain (modelAtlas h r) w)

theorem reduced_space : Reduced (space h r) := by
  intro w
  have := (normal_space h r w).1
  infer_instance

/-- Identification of sheaves of rings, not just of stalks or groups. -/
def direct_ring :
    (TopCat.Sheaf.pushforward RingCat (ν h r).val.base).obj
        (structureSheaf (space h r)) ≅ rings h r :=
  sheafEquiv (modelAtlas h r)

/-- The same identification is linear over the given structure sheaf. -/
def direct_module :
    (Modules.direct (ThickModel.ringed (ν h r))).obj
      (SheafOfModules.unit (structureSheaf (space h r))) ≅ sheaf h r :=
  moduleEquiv (modelAtlas h r)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

