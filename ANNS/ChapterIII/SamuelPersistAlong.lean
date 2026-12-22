module

public import ANNS.ChapterIII.SamuelPersistRoute

/-! # ANNS III.2.71–72. Carrying the reduction through every open restriction and every blowup -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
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

/-- The induction hypothesis for genuinely better profiles. -/
def After (m : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ {R : LocRingSpC} {A : FiniteIdeal R} {Γ : Comparisons R} {K : Set R.space},
    PresentationOfSize A m → Γ.Generated → Γ.Keeps A → IsCompact K →
    (∀ x ∈ K, Better (ranks A x) H) → Lowering Γ A K

theorem Marker.along (a : PresentationOfSize A m) (u₀ : H₀ 1 = 0)
    (v₀ : RankBounds A m H₀ k₀) (p₀ : PersistsHigh) (iw : After m H₀)
    (v : EquivariantResolution Δ₁ Y N n X) :
    ∀ {π : T ⟶ R} {k : ℕ} {r : Route π k} {D : FiniteIdeal T},
      Marker h Γ A H₀ k₀ (rowCount m k₀) M n → r.Follow M n N →
      StrictData (A.pull π) D (r.exceptionalProduct h) →
      PresentationOfSize D m → Δ₁.Generated → Δ₁.Keeps D → IsCompact X →
      Lowering Δ₁ D X := by
  induction v with
  | finish e =>
    intro π k r D a₀ a₁ s₁ a' g' z c
    exact iw a' g' z c (Marker.next a a' a₀ a₁ s₁ u₀ v₀ e)
  | @shrink T S Δ Y X N n i hi e _ ih =>
    intro π k r D a₀ a₁ s₁ a' g' z c
    exact .shrink i e (ih a₀ (a₁.comp (Route.chart_follow N n i))
      (s₁.route_chart i) (a'.pull i) (g'.chart i) (z.pull g' (.chart i))
      (compact_preimage_open i e c))
  | @blow T S Δ Y X W N n ρ b t _ w _ ih =>
    intro π k r D a₀ a₁ s₁ a' g' z c
    have j := (centre_iff a'.manifold N.finite b.smooth).mp t
    have e := j.trans (Marker.high a a' a₀ a₁ s₁ u₀ v₀ p₀)
    exact .blow b e w (ih a₀ (a₁.comp (Route.blow_follow b t))
      (s₁.route_blow b) (a'.proper b) (g'.blow a'.manifold b w)
      (z.proper g' b w) (b.over.proper.isCompact_preimage c))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
