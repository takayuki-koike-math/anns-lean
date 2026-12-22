module

public import ANNS.ChapterIII.MarkedRouteSteps

/-! # ANNS III.2.71–72. Giraud and maximal contact along a fixed admissible sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}

namespace Route.Follow

theorem inherited (f : r.Follow A (n+d) D) (e : B ≤ A.derived h d) :
    ∃ E, r.Follow B n E ∧ E ≤ D.derived (r.manifold h) d := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f,← FiniteIdeal.derived_open h]
    exact ⟨_,chart_follow _ _ _,FiniteIdeal.pull_le i e⟩
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    exact ⟨_,blow_follow t _,FiniteIdeal.inherited h t a e⟩
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    obtain ⟨C',p,l⟩ := ih u e
    obtain ⟨B',q,j⟩ := il v l
    exact ⟨B',p.comp q,j⟩

theorem giraud (f : r.Follow A (n+d) D) (h : IsComplexManifold R) :
    ∃ E, r.Follow (A.derived h d) n E ∧ E ≤ D.derived (r.manifold h) d :=
  f.inherited le_rfl

theorem contact (f : r.Follow A (1+n) D) (w : Contact h A n B) :
    ∃ E, r.Follow B 1 E ∧ Contact (r.manifold h) D n E := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    exact ⟨_,chart_follow _ _ _,w.restrict i⟩
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    exact ⟨_,blow_follow t _,w.up t a⟩
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    obtain ⟨C',p,l⟩ := ih u w
    obtain ⟨B',q,j⟩ := il v l
    exact ⟨B',p.comp q,j⟩

theorem persists (f : r.Follow A (1+n) D) (w : Contact h A n B) :
    ∃ E, r.Follow B 1 E ∧ SimpleEquation E ∧ locus D.ideal (1+n) ⊆ E.ideal.support := by
  obtain ⟨E,g,c⟩ := f.contact w
  exact ⟨E,g,c.toSimpleEquation,c.subset⟩

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
