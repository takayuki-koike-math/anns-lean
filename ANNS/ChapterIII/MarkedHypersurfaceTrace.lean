module

public import ANNS.ChapterIII.MarkedHypersurfaceSequence
public import ANNS.ChapterIII.MarkedAdaptedSurface
public import ANNS.ChapterIII.MarkedDropPoint

/-! # ANNS III.2.71–72. Solve the transverse contact problem when the coefficient trace is nonzero on every component. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {W₁ W₂ V₂ : Set S.space} {f : M.ideal.object ⟶ S} {u : T ⟶ S}
    {U₂ : Set T.space} {s₁ : S ⟶ R}

namespace CoefficientTransform

variable [Fintype ι] (c : CoefficientTransform A n M C)
include c

theorem adapted_of_dense (z : Boundary (augmented M.ideal.support ℱ))
    (w : AdaptedMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (v : Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ) :
    AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K := by
  apply c.lift_adapted z
  apply AdaptedMaximal.marked w (z.slice_simple c.equation)
    (c.equation.dim_le c.manifold hd)
    (M.ideal.presentation.closed.isProperMap.isCompact_preimage hc) (factorial_pos _)
  exact fun x _ => stalk_ne_bot v
    ((C.pull M.ideal.inclusionMap).ideal.finite_iff.mp (C.pull M.ideal.inclusionMap).finite x)

theorem respects_cartier (z : Boundary (augmented M.ideal.support ℱ))
    (b : Stage (𝟙 R) Z) (e : Z ⊆ locus A.ideal (n+1)) :
    Respects R (M.ideal.support ∪ selected ℱ Finset.univ) Z := by
  have u := z.simple Finset.univ
  rw [selected_augmented] at u
  intro σ _ D h v
  exact Respects.hypersurface u.1 b.smooth (identity_codimension c.manifold b)
    ((e.trans c.subset).trans subset_union_left) h v

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
