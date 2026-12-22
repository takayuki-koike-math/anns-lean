module

public import ANNS.ChapterIII.MarkedLinkImages

/-! # ANNS III.2.71–72. Invariant images and transport of hypersurface comparisons under commuting squares. -/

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

/-- Comparisons induced on the hypersurface by the ambient comparisons factor
through the comparison family of the lower space, also on arbitrary test maps. -/
def Linked (Γ : Comparisons R) (M : FiniteIdeal R)
    (Γ₀ : Comparisons S) (f : M.ideal.object ⟶ S) : Prop :=
  ∀ {T L : LocRingSpC} {i j : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val], Γ.relates i j →
    ∀ (p : L ⟶ T) (l r : L ⟶ M.ideal.object),
      l ≫ M.ideal.inclusionMap = p ≫ i → r ≫ M.ideal.inclusionMap = p ≫ j →
      Γ₀.relates (l ≫ f) (r ≫ f)

theorem Linked.fixed [LocallyRingedSpace.IsOpenImmersion f₀.val]
    (v : Linked Γ M Γ₀ f₀) (a : Γ.Keeps M) (w : Γ₀.Fixed W) :
    Γ.Fixed (centerImage M f₀ W) := by
  intro T i j hi hj e
  obtain ⟨l,r,hl,hr,t,u⟩ := common_slices (a e)
  let _ := comp_open l f₀
  let _ := comp_open r f₀
  rw [centerImage_preimage rfl t,centerImage_preimage (a e) u]
  exact congrArg (fun V => (M.pull i).ideal.inclusionMap.val.base '' V) (w (v e _ l r t u))

/-- Only commutation with the two vertical arrows is needed to transport
the comparison condition to the new hypersurface. -/
theorem Linked.carry (v : Linked Γ M Γ₀ f₀) (g : Γ.Generated) (r : Route π k)
    (u : a ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π)
    (w : f₁ ≫ q = a ≫ f₀) :
    Linked (Γ.carry π) N (Γ₀.carry q) f₁ := by
  intro O X i j hi hj e p l l' h h'
  obtain ⟨B,i₀,j₀,t,_,_,c,t₁,t₂⟩ := g e (r.comp (.chart j))
  change Γ₀.relates ((l ≫ f₁) ≫ q) ((l' ≫ f₁) ≫ q)
  rw [Category.assoc,Category.assoc,w,← Category.assoc,← Category.assoc]
  apply v c (p ≫ t)
  · rw [Category.assoc,u,← Category.assoc,h,Category.assoc,t₁,Category.assoc]
  · rw [Category.assoc,u,← Category.assoc,h',Category.assoc,t₂,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
