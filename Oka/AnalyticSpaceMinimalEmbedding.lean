module

public import Oka.AnalyticSpaceCotangentCoordinates
public import Oka.AnalyticSpaceCotangentAffine
public import Oka.AnalyticSpaceImmersionStable

/-! A point has a closed chart in its exact cotangent dimension, and no smaller chart is possible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open OpenPart

theorem dimension_bound {U : Opens X} (h : x ∈ U) {V : Opens (Coordinates.space I)}
    {j : OpenPart.space U ⟶ OpenPart.space V} (k : ClosedImmersion j) :
    embeddingDimension x ≤ Fintype.card I := by
  let p : U := ⟨x,h⟩
  rw [← OpenPart.dimension U p]
  exact (k.unramified p).dimension_le.trans
    ((OpenPart.dimension V (j.base p)).le.trans (Coordinates.dimension_le _))

theorem minimal_embedding (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (V : Opens (Coordinates.space (Fin (embeddingDimension x))))
      (j : OpenPart.space U ⟶ OpenPart.space V), ClosedImmersion j := by
  obtain ⟨U,l,f,h⟩ := minimal_local_map x
  obtain ⟨Q,r,V,j,m,_⟩ := h.monoAt.chart
  obtain ⟨a,k,_⟩ := OpenPart.iterated U Q
  exact ⟨Open.up U Q,(Open.up_mem U ⟨x,l⟩).mpr r,V,a ≫ j,
    (ClosedImmersion.of_iso (asIso a)).comp m⟩

theorem dimension_upper (X : AnalyticSpace) (n : ℕ) :
    IsOpen {x : X | embeddingDimension x ≤ n} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  obtain ⟨U,k,V,j,m⟩ := minimal_embedding x
  refine Filter.mem_of_superset (U.isOpen.mem_nhds k) (fun y r => ?_)
  exact (dimension_bound r m).trans ((Fintype.card_fin _).le.trans h)
end Oka.Grauert.AnalyticSpace
