module

public import ANNS.ChapterIII.LocalBlowPatches
public import ANNS.ChapterIII.LocalBlowCompact
public import ANNS.ChapterIII.MarkedLocalAxisSquare

/-! # ANNS III.2.71–72. Strict transforms on the unmodified open and restriction of the smoothness test -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1159000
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

theorem SmoothOutside.pull (u : SmoothOutside R Z W) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    SmoothOutside T (i.val.base ⁻¹' Z) (i.val.base ⁻¹' W) := by
  intro x hx e
  obtain ⟨n,t⟩ := u _ hx e
  exact ⟨n,(SmoothLocus.open_iff i Z).mp t⟩

theorem pull_dense (b : Z ⊆ closure (Z \ W)) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    i.val.base ⁻¹' Z ⊆ closure (i.val.base ⁻¹' Z \ i.val.base ⁻¹' W) := by
  have z : IsOpenMap i.val.base := (embedding i).isOpenMap
  rw [← preimage_sdiff,← z.preimage_closure_eq_closure_preimage i.val.base.hom.continuous]
  exact preimage_mono b

theorem strict_off (z : AnalyticSubset R Z)
    (i : T ⟶ G) (d : ∀ x, π.val.base (i.val.base x) ∉ W) :
    i.val.base ⁻¹' strict π W Z = (i ≫ π).val.base ⁻¹' Z := by
  ext x
  exact ⟨fun hx => strict_subset π W (analytic_closed z) hx,
    fun hx => subset_closure (s := π.val.base ⁻¹' (Z \ W)) ⟨hx,d x⟩⟩

theorem SmoothOutside.transform (u : SmoothOutside R Z W) (z : AnalyticSubset R Z)
    (m : Over π W) :
    SmoothOutside G (strict π W Z) (π.val.base ⁻¹' W) := by
  obtain ⟨T,i,hi,e,b⟩ := m.away
  intro x hx d
  obtain ⟨p,rfl⟩ := e.ge d
  have v := u.pull (i ≫ π)
  have k : ∀ y, π.val.base (i.val.base y) ∉ W := fun y => e.le ⟨y,rfl⟩
  obtain ⟨n,t⟩ := v p ((strict_off z i k).le hx) d
  refine ⟨n,(SmoothLocus.open_iff i _).mpr ?_⟩
  rwa [strict_off z i k]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
