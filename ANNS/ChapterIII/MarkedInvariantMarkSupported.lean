module

public import ANNS.ChapterIII.MarkedInvariantMarkMonomial
public import ANNS.ChapterIII.MarkedAdaptedMaximal

/-! # ANNS III.2.71–72. Resolution of invariant invertible factors on a boundary and the zero residual case. -/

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

theorem EquivariantResolution.supported (z : FixedBoundary Γ Z) (e : Γ.Generated)
    (a : Modules.Invertible M.ideal.asModule) (s : M.ideal.support ⊆ Z)
    (g : Γ.Keeps M) (hc : IsCompact K) (hn : 0 < n) :
    EquivariantResolution Γ Z M n K := by
  obtain ⟨U,ι,h,ℱ,b,u,w,p,r,g₀⟩ := z.display e a s g hc
  apply shrink (inclusion R U) (by rw [OpenLift.incl_range]; exact w)
  rw [g₀]
  exact Threshold.invariant_monomial b u hn r.ge (e.chart _) p

theorem ResidualBound.invariant_zero (v : ResidualBound (M*B) n B 0)
    (z : FixedBoundary Γ Z) (e : Γ.Generated)
    (a : Modules.Invertible M.ideal.asModule) (s : M.ideal.support ⊆ Z)
    (g : Γ.Keeps M) (hc : IsCompact K) (hn : 0 < n) :
    EquivariantResolution Γ Z (M*B) n K :=
  (EquivariantResolution.supported z e a s g hc hn).mul_unit z.labelled.simple.1.1.1 e z hc
    (fun _ _ hx => v.zero hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
