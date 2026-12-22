module

public import ANNS.ChapterIII.MarkedInvariantSurfaceTwo

/-! # ANNS III.2.71–72. A comparison that only remembers congruence on the last differential ideal. -/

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
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}

/-- A comparison with two open arrows congruent to one another on both
pullbacks of the last differential ideal. The arrows need not preserve A. -/
structure ClosePair (h : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ) (x : R.space) where
  space : LocRingSpC
  left : space ⟶ R
  right : space ⟶ R
  center : space.space
  lOpen : LocallyRingedSpace.IsOpenImmersion left.val
  rOpen : LocallyRingedSpace.IsOpenImmersion right.val
  lPoint : left.val.base center = x
  rPoint : right.val.base center = x
  nearLeft : AgreeOn left right ((A.derived h n).pull left)
  nearRight : AgreeOn right left ((A.derived h n).pull right)

def EquationChange.closePair
    (c : EquationChange B C (A.derived h n) M H₁ ℱ x) : ClosePair h A n x :=
  ⟨c.space,c.left,c.right,c.center,c.lOpen,c.rOpen,c.lPoint,c.rPoint,
    by rw [c.last]; exact c.fixed,c.fixed.symm⟩

theorem ClosePair.same_inverse (c : ClosePair h A n x) (w : Z ⊆ locus A.ideal (n+1)) :
    c.left.val.base ⁻¹' Z = c.right.val.base ⁻¹' Z := by
  have t : Z ⊆ (A.derived h n).ideal.support := by
    rw [FiniteIdeal.derived_support]
    exact w
  ext z
  constructor
  · intro hz
    have v := (c.nearLeft z (by rw [FiniteIdeal.support_pull]; exact t hz)).point
    change c.right.val.base z ∈ Z
    exact v ▸ (show c.left.val.base z ∈ Z from hz)
  intro hz
  have v := (c.nearRight z (by rw [FiniteIdeal.support_pull]; exact t hz)).point
  change c.left.val.base z ∈ Z
  exact v ▸ (show c.right.val.base z ∈ Z from hz)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
