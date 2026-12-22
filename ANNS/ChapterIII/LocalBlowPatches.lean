module

public import ANNS.ChapterIII.LocalBlowAny
public import ANNS.ChapterIII.ParallelProjection

/-! # ANNS III.2.71–72. Disjoint open neighborhoods carrying independent finite sequences of unbounded length -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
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

/-- Pairwise disjoint open neighborhoods meeting W in compact sets. Only
the set W needs to be covered, not the surrounding complex space. -/
structure DisjointPatches (F : Parallel.Family ι R) (W : Set R.space) : Prop where
  opened : ∀ j, LocallyRingedSpace.IsOpenImmersion (F.proj j).val
  covers : ∀ x ∈ W, ∃ (j : ι) (y : (F.obj j).space), (F.proj j).val.base y = x
  apart : ∀ j k (x : (F.obj j).space) (y : (F.obj k).space),
    (F.proj j).val.base x = (F.proj k).val.base y → j = k
  compact : ∀ j, IsCompact ((F.proj j).val.base ⁻¹' W)

theorem DisjointPatches.open_map (a : DisjointPatches F W) :
    LocallyRingedSpace.IsOpenImmersion F.projection.val := by
  apply F.open_of_enter
  · intro x y e
    obtain ⟨i,p,rfl⟩ := F.covered x
    obtain ⟨j,q,rfl⟩ := F.covered y
    rw [F.project,F.project] at e
    have u := a.apart i j p q e
    subst j
    let _ := a.opened i
    rw [(embedding (F.proj i)).injective e]
  intro j
  rw [F.enter_projection]
  exact a.opened j

theorem DisjointPatches.cover_map (a : DisjointPatches F W) :
    W ⊆ range F.projection.val.base := by
  intro x hx
  obtain ⟨j,q,rfl⟩ := a.covers x hx
  exact ⟨_,F.project j q⟩

theorem DisjointPatches.squares [Countable ι] (a : DisjointPatches F W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (Y : ι → LocRingSpC) (f : ∀ j, Y j ⟶ F.obj j)
    (s : ∀ j, ∃ n, Steps (f j) ((F.proj j).val.base ⁻¹' W) n) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      ∀ j, Nonempty (Square (F.proj j) (f j) π) := by
  let _ := a.open_map
  let P : Parallel.Family ι R := ⟨Y,fun j => f j ≫ F.proj j⟩
  have v (j : ι) : Nonempty (Tower (f j)
      ((F.enter j).val.base ⁻¹' (F.projection.val.base ⁻¹' W))) := by
    rw [F.projection_slice]
    obtain ⟨n,b⟩ := s j
    obtain ⟨t,_⟩ := Prefix.of_steps b
    exact ⟨t⟩
  have z := analytic_preimage w F.projection
  have e : Dense (F.projection.val.base ⁻¹' W)ᶜ :=
    d.preimage (embedding F.projection).isOpenMap
  let t := P.tower F (fun j => (v j).some) z e
  have b : ModificationByCenters (P.map F f) (F.projection.val.base ⁻¹' W) :=
    ⟨t.modification z e,of_tower t⟩
  obtain ⟨G,π,p,⟨D⟩⟩ := extend_local F.projection h hr w a.cover_map b
  refine ⟨G,π,p,?_⟩
  intro j
  obtain ⟨E⟩ := P.square F f j
  rw [← F.enter_projection j]
  exact ⟨nested D E⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
