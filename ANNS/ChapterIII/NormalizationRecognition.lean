module

public import ANNS.ChapterIII.NormalizationTestOpen
public import Oka.NormalizeModificationImage

/-! # III.2.167. The original normalization predicate follows from recognition on the reduced model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

include n in
theorem explicit_normal : NormalSpace (OkaSpace.object (ofReduced b)) := by
  intro x
  let e := OkaSpace.atStalk (ofReduced b) x
  let : CommRing ((ofReduced b).LocalRing x) := AnalyticSpace.localComm (ofReduced b) x
  exact normal_transport e.symm ((normalAt_iff_domain b).mp (n.normal x))

include n in
theorem recognize : IsNormalization h r (explicitMap h r b u) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  refine ⟨OkaSpace.complex (ofReduced b),explicit_normal h r b u n,
    ⟨n.proper,n.finite.finite⟩,n.onto,?_,explicit_over_normal h r b u n,
    ⟨n.modification.weakModuleImage n.normal⟩,
    n.modification.weakRingImage n.normal,?_⟩
  · rw [← regular_eq h r]
    exact n.dense
  · change u.ringMap ≫ (n.modification.ringImage n.normal).inv ≫
      (sheafEquiv (modelAtlas h r)).hom =
      (projectionMap (modelFunctions h r)).ringMap ≫ (sheafEquiv (modelAtlas h r)).hom
    rw [← n.modification.ringImage_comm n.normal,Category.assoc,Iso.hom_inv_id_assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization
