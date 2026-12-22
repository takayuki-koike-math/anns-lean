module

public import ANNS.ChapterIII.SeparateSteps

/-! # ANNS III.2.71–72. Gluing invertible total transforms over two parts of the nonunit set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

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
variable {I : DefiningIdeal R}
open LocalEquation

theorem invertible_two (i : T ⟶ R) (b : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (ha : AnalyticSubset R I.support) (hw : I.support ⊆ range i.val.base ∪ range b.val.base)
    (u : Modules.Invertible (extendIdeal i I).asModule)
    (v : Modules.Invertible (extendIdeal b I).asModule) :
    Modules.Invertible I.asModule := by
  apply invertible_iff_local.mpr
  intro x
  by_cases hx : x ∈ I.support
  · rcases hw hx with ⟨p,rfl⟩|⟨q,rfl⟩
    · exact generator_from_open i u p
    exact generator_from_open b v q
  let j := inclusion R (outside ha)
  have h : (extendIdeal j I).support = ∅ := by
    rw [extend_support]
    exact Set.eq_empty_iff_forall_notMem.mpr fun y => y.property
  have t : Modules.Invertible (extendIdeal j I).asModule := by
    rw [unit_of_empty h]
    exact unit_invertible _
  exact generator_from_open j t ⟨x,hx⟩

theorem Side.support (f : Side i W Z) (e : I.support = W ∪ Z) :
    (extendIdeal i I).support = i.val.base ⁻¹' W := by
  rw [extend_support,e]
  ext x
  exact or_iff_left (f.avoids ⟨x,rfl⟩)

theorem pair_invertible (a : PairBase R W Z) (e : I.support = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W) (D : Square i ρ π) (B : Square b σ π)
    (u : Modules.Invertible (extendIdeal ρ (extendIdeal i I)).asModule)
    (v : Modules.Invertible (extendIdeal σ (extendIdeal b I)).asModule) :
    Modules.Invertible (extendIdeal π I).asModule := by
  apply invertible_two D.lift B.lift
  · rw [extend_support,e]
    exact analytic_preimage (Branches.analytic_union a.left a.right) π
  · rw [extend_support,e,preimage_union]
    exact union_subset_union (D.above_support f.covers) (B.above_support g.covers)
  · rwa [D.ideal]
  rwa [B.ideal]

variable [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]

theorem pair_resolution (a : PairBase R W Z) (e : I.support = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : LogResolution (extendIdeal i I) ρ) (v : LogResolution (extendIdeal b I) σ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution I π ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) := by
  obtain ⟨n,t⟩ := u.steps
  obtain ⟨m,s⟩ := v.steps
  have x := u.principal.normal
  have y := v.principal.normal
  rw [f.support e] at t x
  rw [g.support (e.trans (union_comm _ _))] at s y
  obtain ⟨G,π,r,hG,c,⟨D⟩,⟨B⟩⟩ := pair_normal a f g t s u.smooth v.smooth x y
  have j := pair_invertible a e f g D B u.principal.invertible v.principal.invertible
  refine ⟨G,π,resolve_of_steps (n := n+m) ?_ ?_ hG ?_ ⟨j,?_⟩,⟨D⟩,⟨B⟩⟩
  · rw [e]
    exact Branches.analytic_union a.left a.right
  · rw [e]
    exact a.dense
  · rwa [e]
  rwa [e]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
