module

public import ANNS.ChapterIII.PluriharmonicWindows
public import ANNS.ChapterIII.TrivializingFunctions

/-! # ANNS III.2.78. Contractible coordinate neighborhoods for a possibly varying dimensional analytic atlas. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

theorem contractible_windows (A : Atlas X) : StronglyLocallyContractibleSpace X := by
  constructor
  intro x
  apply Filter.hasBasis_self.mpr
  intro T h
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  let a := A.chart x
  have hm : a.e x ∈ coordsOn a U := mem_coords (A.mem x) hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (open_coords _ ho) _ hm
  let W := ball (a.e x) r
  have hw : a.e x ∈ W := mem_ball_self hr
  obtain ⟨hy,hv,_,he,_⟩ := connected_window (A.mem x) isOpen_ball (convex_ball _ _) hs hw
  let : ContractibleSpace W := (convex_ball _ _).contractibleSpace ⟨_,hw⟩
  have ht : W ⊆ a.e.symm.source := fun _ hz ↦ (hs hz).1
  let e : W ≃ₜ (a.e.symm '' W) := a.e.symm.homeomorphOfImageSubsetSource ht rfl
  exact ⟨_,hv.mem_nhds hy,e.symm.contractibleSpace,he.trans hu⟩

theorem locally_contractible (A : Atlas X) : LocallyContractibleSpace X := by
  let := A.contractible_windows
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem locally_path_connected (A : Atlas X) : LocallyPathConnectedSpace X :=
  OrderedCech.TopologicalComparison.SingularEdge.locally_path_connected (X := TopCat.of X)
    A.locally_contractible

end Atlas

end ANNS.ChapterIII.ComplexGeometry
