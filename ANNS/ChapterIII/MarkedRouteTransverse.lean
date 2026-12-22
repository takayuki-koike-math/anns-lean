module

public import ANNS.ChapterIII.MarkedTransverseTransform

/-! # ANNS III.2.71–72. Transverse control along the entire admissible sequence -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

namespace Route.Follow

theorem transverse (h : IsComplexManifold R) (f : r.Follow M 1 N)
    (u : r.Follow A (n+1) D) (v : r.Follow B n E) (a : TransverseAlong M A B) :
    TransverseAlong N D E := by
  induction r with
  | chart i =>
    rw [show N = M.pull i from f,show D = A.pull i from u,show E = B.pull i from v]
    exact a.pull i
  | blow t =>
    obtain ⟨p,rfl⟩ := f
    obtain ⟨q,rfl⟩ := u
    obtain ⟨s,rfl⟩ := v
    exact a.up h t p q s
  | comp r s ih il =>
    obtain ⟨H',f₁,f₂⟩ := f
    obtain ⟨D',u₁,u₂⟩ := u
    obtain ⟨E',v₁,v₂⟩ := v
    exact il (r.manifold h) f₂ u₂ v₂ (ih h f₁ u₁ v₁ a)

theorem successive (h : IsComplexManifold R) (f : r.Follow M 1 N)
    (u : r.Follow A (n+1) D) (a : SimpleEquation M) :
    ∃ E, r.Follow (A.derived h 1) n E ∧ E ≤ D.derived (r.manifold h) 1 ∧
      TransverseAlong N D E := by
  obtain ⟨E,v,p⟩ := u.giraud h
  exact ⟨E,v,p,f.transverse h u v (a.transverse h A)⟩

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
