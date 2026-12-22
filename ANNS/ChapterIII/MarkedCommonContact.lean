module

public import ANNS.ChapterIII.MarkedCommonRealize

/-! # ANNS III.2.71–72. Comparison of transverse maximal contacts along the cosupport. -/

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

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

/-- The analytic comparison of two transverse maximal contacts near a given
point of the cosupport. No transversality between the contacts is required. -/
theorem Contact.change [Finite ι] (u : Contact h A n M) (v : Contact h A n H₁)
    (a : Boundary (augmented M.ideal.support ℱ))
    (b : Boundary (augmented H₁.ideal.support ℱ)) (p : x ∈ locus A.ideal (n+1)) :
    Nonempty (EquationChange (A.homogenize h n) ((A.homogenize h n).coefficient h n)
      (A.derived h n) M H₁ ℱ x) := by
  rw [Nat.add_comm] at p
  obtain ⟨c⟩ := shared_parameters a b u.toSimpleEquation v.toSimpleEquation
    (u.subset p) (v.subset p)
  exact c.change a.forget u.inside v.inside

namespace EquationChange

variable {D₀ : FiniteIdeal R} (c : EquationChange A C D₀ M H₁ ℱ x)
include c

theorem fix (z : c.space.space) (u : c.right.val.base z ∈ D₀.ideal.support) :
    c.left.val.base z = c.right.val.base z :=
  (c.fixed z (by rw [FiniteIdeal.support_pull]; exact u)).point

theorem same_preimage (v : Z ⊆ D₀.ideal.support) :
    c.left.val.base ⁻¹' Z = c.right.val.base ⁻¹' Z := by
  apply c.fixed.same_inverse
  · rw [← c.last,FiniteIdeal.support_pull]
    exact preimage_mono v
  · rw [FiniteIdeal.support_pull]
    exact preimage_mono v

theorem equal_on (v : Z ⊆ D₀.ideal.support) :
    Set.EqOn c.left.val.base c.right.val.base (c.right.val.base ⁻¹' Z) :=
  fun z hz => c.fix z (v hz)

end EquationChange

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
