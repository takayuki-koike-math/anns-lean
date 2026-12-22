module

public import ANNS.ChapterIII.MarkedMultiplicityStalk

/-! # ANNS III.2.71–72. Order strata on a single branch and invariant closed multiplicity layers. -/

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
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold

/-- The points on just one labelled branch where the order is exactly n. -/
def stratumOrder (ℱ : ι → Set R.space) (A : FiniteIdeal R) (i : ι) (n : ℕ) : Set R.space :=
  {x | through ℱ x = {i}} ∩ (locus A.ideal n \ locus A.ideal (n+1))

/-- Separate pieces of a labelled hypersurface by their generic multiplicities. -/
def layers (ℱ : ι → Set R.space) (A : FiniteIdeal R) (d : ℕ) :
    ι × Fin (d+1) → Set R.space :=
  fun i => closure (stratumOrder ℱ A i.1 i.2.val)

theorem stratumOrder.subset (b : Boundary ℱ) (i : ι) (A : FiniteIdeal R) (n : ℕ) :
    closure (stratumOrder ℱ A i n) ⊆ ℱ i := by
  apply closure_minimal _ (b.closed i)
  intro y hy
  change i ∈ through ℱ y
  rw [show through ℱ y = {i} from hy.1]
  exact mem_singleton _

theorem Comparisons.Labels.layers (a : Γ.Labels ℱ) (b : Γ.Keeps A) (d : ℕ) :
    Γ.Labels (Marked.layers ℱ A d) := by
  intro p S i j hi hj t
  have e : i.val.base ⁻¹' {x | through ℱ x = {p.1}} =
      j.val.base ⁻¹' {x | through ℱ x = {p.1}} := by
    ext y
    have v : through ℱ (i.val.base y) = through ℱ (j.val.base y) :=
      Set.ext fun k => Set.ext_iff.mp (a k t) y
    exact iff_of_eq (congrArg (· = {p.1}) v)
  have hi' : IsOpenMap i.val.base := hi.base_open.isOpenMap
  have hj' : IsOpenMap j.val.base := hj.base_open.isOpenMap
  rw [Marked.layers,hi'.preimage_closure_eq_closure_preimage
    i.val.base.hom.continuous,hj'.preimage_closure_eq_closure_preimage
    j.val.base.hom.continuous,stratumOrder,preimage_inter,preimage_inter,
    preimage_sdiff,preimage_sdiff]
  exact congrArg closure (congrArg₂ (· ∩ ·) e
    (congrArg₂ (· \ ·) (b.order _ t) (b.order _ t)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
