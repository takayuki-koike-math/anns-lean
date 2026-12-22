module

public import ANNS.ChapterIII.LocalBlowPatches
public import ANNS.ChapterIII.TowerIdentityExtension
public import ANNS.ChapterIII.ResolutionTowerPull

/-! # ANNS III.2.71–72. Extension of a tower for a prescribed global modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1130000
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

/-- Extending by the identity can retain the prescribed final map. -/
theorem tower_across [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i ρ π) (a : Over π W) (c : W ⊆ range i.val.base)
    (u : Tower ρ (i.val.base ⁻¹' W)) : Nonempty (Tower π W) := by
  let b := inclusion R (outside a.analytic)
  have hb : range b.val.base = Wᶜ := OpenLift.incl_range _ _
  let E : Extend.Patch i b ρ := ⟨G,π,D,(off_square a).some⟩
  let P := fun n => (Extend.exists_patch (i := i) hb (u.initial_over
    (analytic_preimage a.analytic i) (dense_open i a.downstairs) n)).some
  exact Extend.sequence a.analytic a.downstairs c hb (cover_complement i a.analytic c)
    u E P a.target a.targetReduced

theorem tower_across_iff [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i ρ π) (a : Over π W) (c : W ⊆ range i.val.base) :
    Nonempty (Tower π W) ↔ Nonempty (Tower ρ (i.val.base ⁻¹' W)) := by
  refine ⟨fun ⟨t⟩ => ?_,fun ⟨t⟩ => tower_across D a c t⟩
  exact ⟨Levels.pull t D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
