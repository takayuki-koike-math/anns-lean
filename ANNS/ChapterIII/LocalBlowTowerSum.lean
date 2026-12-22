module

public import ANNS.ChapterIII.LocalBlowTowerAcross

/-! # ANNS III.2.71–72. Combining towers over disjoint neighborhoods on a fixed modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1320000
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

/-- A disjoint union of full inverse image squares is still a full
square over the disjoint union, with the same prescribed global map. -/
theorem DisjointPatches.sum_square (a : DisjointPatches F W)
    (Y : ι → LocRingSpC) (f : ∀ j, Y j ⟶ F.obj j)
    (D : ∀ j, Square (F.proj j) (f j) π) :
    ∃ P : Parallel.Family ι G, ∃ g : ∀ j, P.obj j ⟶ F.obj j,
      Nonempty (Square F.projection (P.map F g) π) ∧
      ∀ j, Nonempty (Square (F.proj j) (g j) π) := by
  let P : Parallel.Family ι G := ⟨Y,fun j => (D j).lift⟩
  refine ⟨P,f,⟨P.projection,?_,?_,?_⟩,fun j => ⟨D j⟩⟩
  · apply P.open_of_enter
    · intro x y e
      obtain ⟨i,p,rfl⟩ := P.covered x
      obtain ⟨j,q,rfl⟩ := P.covered y
      rw [P.project,P.project] at e
      have r := a.apart i j _ _ (((D i).point p).symm.trans
        ((congrArg π.val.base e).trans ((D j).point q)))
      subst j
      rw [show p = q from (embedding (D i).lift).injective e]
    intro j
    rw [P.enter_projection]
    exact (D j).immersion
  · apply P.ext
    intro j
    rw [← Category.assoc,P.enter_projection,← Category.assoc,P.enter_map,
      Category.assoc,F.enter_projection]
    exact (D j).comm
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨j,p,rfl⟩ := P.covered y
      rw [P.project]
      exact ⟨(F.enter j).val.base ((f j).val.base p),
        (F.project _ _).trans ((D j).point p).symm⟩
    rintro ⟨y,e⟩
    obtain ⟨j,p,rfl⟩ := F.covered y
    rw [F.project] at e
    obtain ⟨q,r⟩ := (D j).above (x := x) ⟨p,e⟩
    exact ⟨(P.enter j).val.base q,(P.project _ _).trans r⟩

theorem DisjointPatches.tower [Countable ι] (a : DisjointPatches F W)
    (h : Over π W)
    (b : ∀ j, ∀ {S : LocRingSpC} {ρ : S ⟶ F.obj j}, Square (F.proj j) ρ π →
      Nonempty (Tower ρ ((F.proj j).val.base ⁻¹' W))) : Nonempty (Tower π W) := by
  have sq (j : ι) : ∃ (T : LocRingSpC) (ρ : T ⟶ F.obj j),
      Nonempty (Square (F.proj j) ρ π) := by
    let _ := a.opened j
    exact inverse_image _ _
  choose Y f d using sq
  obtain ⟨P,g,⟨E⟩,v⟩ := a.sum_square Y f fun j => (d j).some
  have t (j : ι) : Nonempty (Tower (g j)
      ((F.enter j).val.base ⁻¹' (F.projection.val.base ⁻¹' W))) := by
    rw [F.projection_slice]
    exact b j (v j).some
  let _ := a.open_map
  exact tower_across E h a.cover_map
    (P.tower F (fun j => (t j).some) (analytic_preimage h.analytic F.projection)
      (dense_open F.projection h.downstairs))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
