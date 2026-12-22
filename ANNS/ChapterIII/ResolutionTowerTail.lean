module

public import ANNS.ChapterIII.ResolutionTowerChain

/-! # ANNS III.2.71–72. The maps from a fixed final inverse image -/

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
variable [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)

theorem lift_tail (n : ℕ) :
    ∃ v : S ⟶ (level t i n).obj, v ≫ (level t i n).square.lift = D.lift ≫ t.tail n := by
  apply (level t i n).square.factor
  rw [Category.assoc,← t.factor,D.comm]
  rintro _ ⟨x,rfl⟩
  exact ⟨ρ.val.base x,rfl⟩

def tail (n : ℕ) : S ⟶ (level t i n).obj := (lift_tail t D n).choose

theorem tail_comm (n : ℕ) :
    D.lift ≫ t.tail n = tail t D n ≫ (level t i n).square.lift :=
  (lift_tail t D n).choose_spec.symm

theorem tail_unique (n : ℕ) {v : S ⟶ (level t i n).obj}
    (he : D.lift ≫ t.tail n = v ≫ (level t i n).square.lift) : v = tail t D n := by
  have := OpenLift.mono (level t i n).square.lift
  exact (cancel_mono _).mp (he.symm.trans (tail_comm t D n))

theorem compatible (n : ℕ) : tail t D n = tail t D (n+1) ≫ edge t i n := by
  symm
  apply tail_unique
  rw [t.compatible,← Category.assoc,tail_comm t D (n+1),Category.assoc,
    edge_comm,Category.assoc]

theorem factor (n : ℕ) : ρ = tail t D n ≫ (level t i n).map := by
  have := OpenLift.mono i
  apply (cancel_mono i).mp
  rw [Category.assoc,← (level t i n).square.comm,← Category.assoc,← tail_comm,
    Category.assoc,← t.factor,D.comm]

def tail_square (n : ℕ) :
    Square (level t i n).square.lift (tail t D n) (t.tail n) where
  lift := D.lift
  immersion := D.immersion
  comm := tail_comm t D n
  full := by
    rw [D.full,(level t i n).square.full]
    exact congrArg (fun u : G ⟶ R => u.val.base ⁻¹' range i.val.base) (t.factor n)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels
