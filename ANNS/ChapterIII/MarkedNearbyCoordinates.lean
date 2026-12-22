module

public import ANNS.ChapterIII.MarkedReparamJoint
public import ANNS.ChapterIII.BasedGermMap

/-! # ANNS III.2.71–72. A finite family of chart sections separating points on an open image. -/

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

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

theorem pointMap_value (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x)
    (a : LocalRing R x) : T.germValue y (pointMap φ y e a) = R.germValue x a := by
  subst x
  exact Cartier.Puncture.sharp_residue φ y _

variable (a₀ : model Ω ⟶ R) [LocallyRingedSpace.IsOpenImmersion a₀.val]

def chartSection (j : Fin m) : Sections R.space (imageOpen a₀ ⊤) :=
  LocRingSpC.extend a₀ ⊤ (coord Ω j)

def chartGerm (x : R.space) (v : x ∈ imageOpen a₀ ⊤) (j : Fin m) : LocalRing R x :=
  germAt R v (chartSection a₀ j)

theorem chart_read (p : Ω) (j : Fin m) :
    Pullback.sharp a₀ p (chartGerm a₀ (a₀.val.base p) ⟨p,trivial,rfl⟩ j) = variableGerm p j :=
  extend_germ a₀ (coord Ω j) (show p ∈ (⊤ : Opens (model Ω).space) from trivial)

theorem chart_value (p : Ω) (j : Fin m) :
    R.germValue (a₀.val.base p) (chartGerm a₀ (a₀.val.base p) ⟨p,trivial,rfl⟩ j) = p.val j := by
  rw [← pointMap_value a₀ p rfl,pointMap_self,chart_read]
  exact coord_value p j

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
