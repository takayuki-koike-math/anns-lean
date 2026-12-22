module

public import ANNS.ChapterIII.ResolutionTowerTail

/-! # ANNS III.2.71–72. Preserving local finiteness over compact sets -/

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

theorem finite (K : Set T.space) (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∃ B ⊆ (level t i n).map.val.base ⁻¹' ((i.val.base ⁻¹' W) \ K),
      Over (tail t D n) B ∧ Over (edge t i n) B := by
  filter_upwards [t.finite _ (hk.image (embedding i).continuous)] with n hn
  obtain ⟨Z,hz,ht,he⟩ := hn
  refine ⟨_,?_,modification (tail_square t D n) ht,modification (edge_square t i n) he⟩
  intro y hy
  have h := hz (show (level t i n).square.lift.val.base y ∈ Z from hy)
  rw [mem_preimage,(level t i n).square.point] at h
  exact ⟨h.1,fun u => h.2 (mem_image_of_mem _ u)⟩

def pull : Tower ρ (i.val.base ⁻¹' W) where
  level n := (level t i n).obj
  initial n := (level t i n).map
  edge := edge t i
  tail := tail t D
  start := empty (level t i 0).square t.start
  next := next t i
  stage := stage t i
  compatible := compatible t D
  factor := factor t D
  finite := finite t D

def comparison : TowerSquare i (pull t D) t where
  total := D
  level n := (level t i n).square
  edge := edge_comm t i
  tail := tail_comm t D

theorem restrict_tower (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (u : Tower ρ (i.val.base ⁻¹' W)),
      Nonempty (TowerSquare i u t) := by
  obtain ⟨S,ρ,⟨B⟩⟩ := inverse_image i π
  exact ⟨S,ρ,pull t B,⟨comparison t B⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels
