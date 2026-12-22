module

public import ANNS.ChapterIII.MarkedResidualProduct

/-! # ANNS III.2.71–72. Recovering a controlled transform of the other factor from a sharp residual bound -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}

theorem ResidualBound.split (a : ResidualBound (M*B) (n+m) B m)
    (g : IsComplexManifold R) (f : r.Follow (M*B) (n+m) D) (u : r.Follow B m E) :
    ∃ N, r.Follow M n N ∧ D=N*E := by
  induction r with
  | chart i =>
    exact ⟨_,Route.chart_follow M n i, by
      rw [show D = (M*B).pull i from f,show E=B.pull i from u,FiniteIdeal.pull_mul]⟩
  | blow b =>
    obtain ⟨z,rfl⟩ := f
    obtain ⟨v,rfl⟩ := u
    have t := a.factor g b.smooth z v
    exact ⟨_,Route.blow_follow b t,FiniteIdeal.up_mul b t v⟩
  | comp r s ih il =>
    obtain ⟨P,h,t⟩ := f
    obtain ⟨Q,y,z⟩ := u
    obtain ⟨L,v,rfl⟩ := ih a g h y
    obtain ⟨N,w,l⟩ := il (a.follow g h y) (r.manifold g) t z
    exact ⟨N,v.comp w,l⟩

theorem ResidualBound.split_le (a : ResidualBound (M*B) n B m)
    (g : IsComplexManifold R) (f : r.Follow (M*B) n D) (u : r.Follow B m E)
    (w : m ≤ n) : ∃ N, r.Follow M (n-m) N ∧ D=N*E := by
  obtain ⟨d,rfl⟩ : ∃ d, n=d+m := ⟨n-m,by omega⟩
  rw [Nat.add_sub_cancel]
  exact a.split g f u

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
