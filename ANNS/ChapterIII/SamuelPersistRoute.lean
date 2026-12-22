module

public import ANNS.ChapterIII.SamuelPersistCenter

/-! # ANNS III.2.71–72. Recording the strict transform along the auxiliary resolution -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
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

variable {c₀ k₀ : ℕ} {ε : LocalRing T y}
variable {Δ₁ : Comparisons T} {Γ₁ : Comparisons S}
open MinimalAmbient

namespace StrictData

theorem route_chart (a : StrictData (A.pull π) D (r.exceptionalProduct h))
    (ρ : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion ρ.val] :
    StrictData (A.pull (ρ ≫ π)) (D.pull ρ)
      ((r.comp (.chart ρ)).exceptionalProduct h) := by
  change StrictData _ _ ((r.exceptionalProduct h).pull ρ * (1 : FiniteIdeal S))
  rw [mul_one,FiniteIdeal.pull_comp]
  exact a.chart ρ

theorem route_blow (a : StrictData (A.pull π) D (r.exceptionalProduct h))
    (b₁ : Stage ρ Y) :
    StrictData (A.pull (ρ ≫ π)) (D.properTransform b₁)
      ((r.comp (.blow b₁)).exceptionalProduct h) := by
  rw [FiniteIdeal.pull_comp]
  exact a.blow b₁ (r.manifold h)

theorem route_id [LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val] (a : PresentationOfSize A m) :
    StrictData (A.pull (𝟙 R)) A ((Route.chart (𝟙 R)).exceptionalProduct h) := by
  rw [FiniteIdeal.pull_id]
  exact start a.reduced

end StrictData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
