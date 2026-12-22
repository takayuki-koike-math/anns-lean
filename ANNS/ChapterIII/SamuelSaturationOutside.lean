module

public import ANNS.ChapterIII.SamuelSaturationData

/-! # ANNS III.2.71–72. Restriction and agreement off the accumulated exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {e u : LocalRing R x} 
open Reduction

namespace StrictData

theorem chart (a : StrictData A B M) (π : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion π.val] :
    StrictData (A.pull π) (B.pull π) (M.pull π) := by
  refine ⟨?_,FiniteIdeal.pull_le π a.inside,?_,?_⟩
  · rw [B.support_pull,← IdentityGluing.vanishing_pull,a.reduced]
    rfl
  · intro y hy
    rw [M.support_pull] at hy
    rw [B.pull_at,A.pull_at,a.outside _ hy]
  rw [B.support_pull,M.support_pull,← preimage_sdiff,
    ← (embedding π).isOpenMap.preimage_closure_eq_closure_preimage π.val.base.hom.continuous,
    a.dense]

theorem over_outside (a : StrictData A B M) (b : Stage π Z) (h : IsComplexManifold R)
    (hy : y ∉ ((M.pull π)*(Route.blow b).exceptionalProduct h).ideal.support) :
    (B.properTransform b).atPoint y = (A.pull π).atPoint y := by
  rw [FiniteIdeal.support_mul,FiniteIdeal.support_pull,Route.exceptional_blow,
    exceptional_support b,mem_union,not_or] at hy
  have t := strict_away b.over (analytic_support _ B.finite) hy.2
  rw [a.reduced] at t
  rw [A.pull_at,← a.outside _ hy.1]
  exact t

end StrictData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
