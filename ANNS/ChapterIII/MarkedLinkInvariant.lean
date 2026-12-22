module

public import ANNS.ChapterIII.MarkedLinkSequence
public import ANNS.ChapterIII.MarkedHypersurfaceInduction

/-! # ANNS III.2.71–72. Invariant coefficient ideals, relative closed parts and reduced equations. -/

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
variable {u : ι → ℕ} {E₀ : Faces ι}
variable {f₀ : M.ideal.object ⟶ S} {f₁ : N.ideal.object ⟶ L}
    {a : N.ideal.object ⟶ M.ideal.object}
    {l₁ l₂ : G.ideal.object ⟶ M.ideal.object} {Δ₀ : Comparisons L}
variable {W₁ W₂ : Set S.space}

namespace Comparisons

theorem Fixed.diff (u : Γ.Fixed Z) (v : Γ.Fixed Z₀) : Γ.Fixed (Z \ Z₀) := by
  intro S i j _ _ t
  rw [preimage_sdiff,preimage_sdiff,u t,v t]

theorem Fixed.closure (u : Γ.Fixed Z) : Γ.Fixed (_root_.closure Z) := by
  intro S i j hi hj t
  have hi' : IsOpenMap i.val.base := hi.base_open.isOpenMap
  have hj' : IsOpenMap j.val.base := hj.base_open.isOpenMap
  rw [hi'.preimage_closure_eq_closure_preimage i.val.base.hom.continuous,
    hj'.preimage_closure_eq_closure_preimage j.val.base.hom.continuous,u t]

theorem Keeps.coefficient (a : Γ.Keeps A) (h : IsComplexManifold R) (n : ℕ) :
    Γ.Keeps (A.coefficient h n) := by
  intro S i j _ _ t
  rw [FiniteIdeal.coefficient_open,FiniteIdeal.coefficient_open,a t]

theorem Keeps.of_support (a : Γ.Fixed M.ideal.support)
    (h : IsComplexManifold R) (v : SimpleEquation M) : Γ.Keeps M := by
  intro S i j _ _ t
  apply FiniteIdeal.ext
  intro z
  change (extendIdeal i M.ideal).atPoint z = (extendIdeal j M.ideal).atPoint z
  rw [← v.reduced h,IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull,a t]

end Comparisons

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
