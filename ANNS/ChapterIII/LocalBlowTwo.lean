module

public import ANNS.ChapterIII.LocalBlowTowerSplit

/-! # ANNS III.2.71–72. Allowing a second sequence after the limit of the first -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
variable {H : Parallel.Family ι G}

/-- The stages and the locally stationary tails are preserved if we
enlarge the allowed support. -/
def widenTower (t : Tower π W) (v : W ⊆ Z) : Tower π Z where
  level := t.level
  initial := t.initial
  edge := t.edge
  tail := t.tail
  start := t.start
  next := t.next
  stage n := by
    rcases t.stage n with e|⟨X,s,a⟩
    · exact Or.inl e
    exact Or.inr ⟨X,s,a.trans (preimage_mono v)⟩
  compatible := t.compatible
  factor := t.factor
  finite K k := by
    filter_upwards [t.finite K k] with n h
    obtain ⟨B,c,e,d⟩ := h
    exact ⟨B,c.trans (preimage_mono (sdiff_subset_sdiff_left v)),e,d⟩

/-- The composite of two sequences ordered by the natural numbers.
The target of the second sequence is exactly the limit of the first. -/
def TwoTowers (π : G ⟶ R) (W : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R) (ρ : G ⟶ T),
    ρ ≫ i = π ∧ Nonempty (Tower i W) ∧ Nonempty (Tower ρ (i.val.base ⁻¹' W))

theorem TwoTowers.of_tower (t : Tower π W) : TwoTowers π W := by
  have g := t.start.target
  have r := t.start.targetReduced
  exact ⟨R,𝟙 _,π,Category.comp_id _,⟨Tower.identity g r W⟩,⟨t⟩⟩

theorem TwoTowers.modification (a : TwoTowers π W)
    (w : AnalyticSubset R W) (d : Dense Wᶜ) : ModificationByCenters π W := by
  obtain ⟨T,i,ρ,rfl,⟨t⟩,⟨v⟩⟩ := a
  have b : ModificationByCenters i W := ⟨t.modification w d,LocalBlowups.of_tower t⟩
  exact b.compose ⟨v.modification (analytic_preimage w i) b.modification.dense,LocalBlowups.of_tower v⟩

theorem TwoTowers.smoothing (a : TwoTowers π (singular R))
    (h : IsComplexSpace R) (hr : Reduced R) (g : IsComplexManifold G) : Smoothing π :=
  ⟨a.modification (SingularLocus.analytic h) (dense_outside h hr),g⟩

theorem first_not_finite (b : ¬ Nonempty (Tower (ψ ≫ π) W))
    (s : Tower ψ (π.val.base ⁻¹' W)) (n : ℕ) : ¬ Steps π W n := by
  intro a
  obtain ⟨t,_⟩ := Prefix.attach a s
  exact b ⟨t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
