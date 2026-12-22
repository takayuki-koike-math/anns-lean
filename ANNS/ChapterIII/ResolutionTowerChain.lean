module

public import ANNS.ChapterIII.ResolutionTowerLevel

/-! # ANNS III.2.71–72. Coherent inverse images at every finite level -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
variable (t : Tower π W)
variable (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]

def level : ∀ n : ℕ, Level i (t.initial n)
  | 0 => Classical.choice (first t i)
  | n+1 => (advance t n (level n)).choose

def edge (n : ℕ) : (level t i (n+1)).obj ⟶ (level t i n).obj :=
  (advance t n (level t i n)).choose_spec.choose

theorem stage (n : ℕ) :
    Admissible (edge t i n) ((level t i n).map.val.base ⁻¹' (i.val.base ⁻¹' W)) :=
  (advance t n (level t i n)).choose_spec.choose_spec.1

theorem next (n : ℕ) :
    (level t i (n+1)).map = edge t i n ≫ (level t i n).map :=
  (advance t n (level t i n)).choose_spec.choose_spec.2.1

theorem edge_comm (n : ℕ) :
    (level t i (n+1)).square.lift ≫ t.edge n = edge t i n ≫ (level t i n).square.lift :=
  (advance t n (level t i n)).choose_spec.choose_spec.2.2

def edge_square (n : ℕ) :
    Square (level t i n).square.lift (edge t i n) (t.edge n) where
  lift := (level t i (n+1)).square.lift
  immersion := (level t i (n+1)).square.immersion
  comm := edge_comm t i n
  full := by
    rw [(level t i (n+1)).square.full,(level t i n).square.full,t.next]
    rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels
