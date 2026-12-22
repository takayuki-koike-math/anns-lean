module

public import ANNS.ChapterIII.MarkedSliceDescentChart

/-! # ANNS III.2.71–72. Membership in invariant subsets via two maps above a comparison. -/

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
variable {c : EquationChange A C B M H₁ ℱ x}
attribute [local instance] SliceChange.lOpen SliceChange.rOpen
variable {u : M.ideal.object.space} {v : H₁.ideal.object.space} {𝒢 : ι → Set S.space}
    {𝒲 : Set L.space} {h₁ : M.ideal.object ⟶ S} {h₂ : H₁.ideal.object ⟶ S}
    {l₁ : N.ideal.object ⟶ L} {l₂ : H₂.ideal.object ⟶ L}

/-- Any invariant subset gives the same answer on two projections through the
same comparison, even if the two lower chart maps are only defined upstairs. -/
theorem Comparisons.Fixed.iff_over {O X X₁ X₂ : LocRingSpC} {Γ : Comparisons S}
    {i j : O ⟶ S} {p : X ⟶ O} {f : X ⟶ X₁} {g : X ⟶ X₂}
    {a : X₁ ⟶ L} {b : X₂ ⟶ L} {z : X.space} {x₁ : X₁.space} {x₂ : X₂.space}
    [LocallyRingedSpace.IsOpenImmersion f.val] [LocallyRingedSpace.IsOpenImmersion g.val]
    [LocallyRingedSpace.IsOpenImmersion a.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (v : (Γ.carry q).Fixed 𝒲) (e : Γ.relates i j)
    (t : (f ≫ a) ≫ q = p ≫ i) (t' : (g ≫ b) ≫ q = p ≫ j)
    (u : f.val.base z = x₁) (w : g.val.base z = x₂) :
    a.val.base x₁ ∈ 𝒲 ↔ b.val.base x₂ ∈ 𝒲 := by
  let _ := comp_open f a
  let _ := comp_open g b
  have s : (Γ.carry q).relates (f ≫ a) (g ≫ b) := by
    change Γ.relates ((f ≫ a) ≫ q) ((g ≫ b) ≫ q)
    rw [t,t']
    exact Γ.precomp e p
  rw [← u,← w]
  exact Set.ext_iff.mp (v s) z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
