module

public import ANNS.ChapterIII.MarkedReparamMatching

/-! # ANNS III.2.71–72. Carrying prescribed principal ideals and labelled coordinate hypersurfaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

namespace Matching

variable (c : Matching s₀ t₀)
include c

theorem principal (A B : FiniteIdeal R) (i : Fin (n+1))
    (ha : A.atPoint x = Ideal.span {s₀ i}) (hb : B.atPoint x = Ideal.span {t₀ i}) :
    (A.pull c.left).atPoint c.center = (B.pull c.right).atPoint c.center := by
  rw [← pointMap_ideal _ _ c.lPoint A,← pointMap_ideal _ _ c.rPoint B,ha,hb,
    Ideal.map_span,Ideal.map_span,image_singleton,image_singleton,c.match_coord]

theorem outside (A B : FiniteIdeal R) (v : x ∉ A.ideal.support)
    (w : x ∉ B.ideal.support) :
    (A.pull c.left).atPoint c.center = (B.pull c.right).atPoint c.center := by
  rw [← pointMap_ideal _ _ c.lPoint A,← pointMap_ideal _ _ c.rPoint B,
    show A.atPoint x = ⊤ from A.ideal.off_support v,
    show B.atPoint x = ⊤ from B.ideal.off_support w,Ideal.map_top,Ideal.map_top]

theorem labels (b : Boundary ℱ)
    (e : ∀ i : through ℱ x, ∃ j, s₀ j = t₀ j ∧
      (vanishing R (ℱ i.val)).atPoint x = Ideal.span {s₀ j}) (l : ι) :
    ((Labels.idealOf b l).pull c.left).atPoint c.center =
      ((Labels.idealOf b l).pull c.right).atPoint c.center := by
  by_cases v : x ∈ ℱ l
  · obtain ⟨j,a,u⟩ := e ⟨l,v⟩
    exact c.principal _ _ j u (by rw [← a]; exact u)
  · have w : x ∉ (Labels.idealOf b l).ideal.support := by rw [Labels.support]; exact v
    exact c.outside _ _ w w

end Matching

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
