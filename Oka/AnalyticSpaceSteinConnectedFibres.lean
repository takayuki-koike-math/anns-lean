module

public import Oka.AnalyticSpaceSteinPointConnected

/-! Connected fibres with injective reduction on global functions characterize universal Stein projections among flat proper maps, with arbitrary nonreduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {X Y Z : AnalyticSpace} (f : X ⟶ Y) (h : IsProperMap f.base)
variable (l : ∀ x, BaseChange.FlatAt f x)

open BaseChange Cohomology

def FibreReducedGlobals (f : X ⟶ Y) : Prop :=
  ∀ y, Function.Injective ((fibreSpace f y).T.map ⊤)

theorem connected_over_point (y : Y) (a : IsConnected (Fiber f.base y)) :
    ConnectedSpace (fibreSpace f y) := by
  have b := connected_fibre (FibreProduct.canonical f (pointIn y)) star a
  rw [fibre_total] at b
  exact connectedSpace_iff_univ.mpr b

include h l
theorem rank_iff_connected :
    (∀ y, hZero f y = 1) ↔
      (∀ y, IsConnected (Fiber f.base y)) ∧ FibreReducedGlobals f := by
  constructor
  · intro a
    refine ⟨(of_rank f h l a).connected,fun y => ?_⟩
    exact ((point_connected _ (pullback_proper f (pointIn y) h)).mp
      ((universal_iff_rank f h l).mpr a pt (pointIn y))).2
  rintro ⟨a,r⟩ y
  have b := pullback_proper f (pointIn y) h
  exact (point_rank _ b).mp ((point_connected _ b).mpr ⟨connected_over_point f y (a y),r y⟩)

theorem universal_iff_connected :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), SteinProjection (pullback.snd f k)) ↔
      (∀ y, IsConnected (Fiber f.base y)) ∧ FibreReducedGlobals f :=
  (universal_iff_rank f h l).trans (rank_iff_connected f h l)

theorem of_connected (a : ∀ y, IsConnected (Fiber f.base y))
    (r : FibreReducedGlobals f) : SteinProjection f :=
  of_rank f h l ((rank_iff_connected f h l).mpr ⟨a,r⟩)

theorem universal_of_reduced (a : ∀ y, IsConnected (Fiber f.base y))
    (r : ∀ y V, Function.Injective ((fibreSpace f y).T.map V))
    (k : Z ⟶ Y) : SteinProjection (pullback.snd f k) :=
  (universal_iff_connected f h l).mpr ⟨a,fun y => r y ⊤⟩ Z k
end SteinProjection
end Oka.Grauert.AnalyticSpace
