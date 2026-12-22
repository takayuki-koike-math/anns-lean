module

public import ANNS.ChapterIII.LocalBlowDepth

/-! # ANNS III.2.71–72. The singular locus of the depth stratum is exactly the next depth -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1240000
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
open Monomial.Separation
open Monomial Monomial.LocalCrossing Monomial.Depth
open Branches ANNS.ChapterIII.Coherence
variable {x : R.space} {y : T.space}
variable {D : ι → Set R.space} {a c : Finset ι}
variable {J : DefiningIdeal R}

attribute [local instance] Piece.immersion Piece.fin

theorem smooth_at_depth {σ : Type} {E : σ → Set R.space} (g : Charts E)
    (h : IsComplexSpace R) (v : 0 < n) (hx : x ∈ atLeast R n) :
    x ∈ regularPart R (atLeast R n) ↔ Depth.count R x = n := by
  obtain ⟨a,p,rfl⟩ := g x
  rw [SmoothLocus.regularPart_iff,Depth.count_open a.enter h a.space]
  have e (k : ℕ) : SmoothLocus.At R (atLeast R n) (a.enter.val.base p) k ↔
      SmoothLocus.At a.obj (atLeast a.obj n) p k := by
    rw [SmoothLocus.open_iff a.enter,a.locus h]
  have u : p ∈ atLeast a.obj n := (a.locus h n).le hx
  exact (exists_congr e).trans (depth_smooth_iff a.good v u)

theorem singular_at_depth {σ : Type} {E : σ → Set R.space} (g : Charts E)
    (h : IsComplexSpace R) (v : 0 < n) :
    singularPart R (atLeast R n) = atLeast R (n+1) := by
  rw [parts (g.analytic h n)]
  ext x
  constructor
  · rintro ⟨hx,e⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hx
      (Ne.symm (mt (smooth_at_depth g h v hx).mpr e)))
  intro hx
  have t : x ∈ atLeast R n := Depth.anti R (Nat.le_succ n) hx
  exact ⟨t,fun a => (Nat.ne_of_lt hx).symm ((smooth_at_depth g h v t).mp a)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
