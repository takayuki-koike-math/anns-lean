module

public import Oka.AnalyticSpaceCoordinatesMorphism
public import Oka.AnalyticSpaceTerminal

/-! The analytic zero subspace of finitely many functions represents their simultaneous vanishing as sections on arbitrary nonreduced tests. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Coordinates
variable {W X Y Z : AnalyticSpace}
variable {T : AnalyticSpace} {I : Type} [Fintype I]

def origin (I : Type) [Fintype I] : pt ⟶ Coordinates.space I :=
  Coordinates.morphism (X := pt) (0 : I → Coeff pt.R ⊤)

def zeroIdeal (s : I → Coeff Y.R ⊤) : ClosedIdeal Y :=
  (pt_closed (origin I)).inverse (Coordinates.morphism s)

theorem zero_iff (s : I → Coeff Y.R ⊤) (f : T ⟶ Y) :
    (zeroIdeal s).Killed f ↔ ∀ i, pull f.lift.σ ⊤ (s i) = 0 := by
  unfold zeroIdeal ClosedImmersion.inverse
  rw [ClosedIdeal.inverse_iff,← (pt_closed (origin I)).criterion]
  have w (g : T ⟶ pt) : g ≫ origin I = f ≫ Coordinates.morphism s ↔
      ∀ i, pull f.lift.σ ⊤ (s i) = 0 := by
    rw [← (Coordinates.equivalence T I).injective.eq_iff]
    change Coordinates.tuple (g ≫ origin I) = Coordinates.tuple (f ≫ Coordinates.morphism s) ↔ _
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [Coordinates.tuple_comp,Coordinates.tuple_comp,origin,Coordinates.tuple_morphism,
      Coordinates.tuple_morphism,Pi.zero_apply,map_zero,eq_comm]
  exact ⟨fun ⟨g,e,_⟩ => (w g).mp e,
    fun e => ⟨toPoint T,(w _).mpr e,fun _ _ => toPoint_unique _ _⟩⟩

theorem zero_pull (s : I → Coeff Y.R ⊤) (i : I) :
    pull (zeroIdeal s).inclusion.lift.σ ⊤ (s i) = 0 :=
  (zero_iff s _).mp (zeroIdeal s).killed i
end Coordinates
end Oka.Grauert.AnalyticSpace
