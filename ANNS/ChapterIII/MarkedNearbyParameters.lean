module

public import ANNS.ChapterIII.MarkedNearbyCoordinates

/-! # ANNS III.2.71–72. Coordinates recentered at any point generate the maximal ideal. -/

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

variable [LocallyRingedSpace.IsOpenImmersion a₀.val]

theorem chart_parameters (v : x ∈ imageOpen a₀ ⊤) :
    maximalIdeal (LocalRing R x) = Ideal.span (range fun j =>
      chartGerm a₀ x v j - constants R x (R.germValue x (chartGerm a₀ x v j))) := by
  obtain ⟨p,_,hp⟩ := v
  change a₀.val.base p = x at hp
  subst x
  have hinj : Function.Injective (Ideal.map (Pullback.sharp a₀ p)) :=
    Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp a₀ p))
      fun J => J.comap_map_of_bijective _ (openStalk a₀ p).bijective
  apply hinj
  rw [map_maximalIdeal_of_surjective (Pullback.sharp a₀ p) (openStalk a₀ p).surjective,parameter_span p,
    Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext j
  simp only [Function.comp_apply,map_sub,chart_value,compatible,chart_read]
  rfl

theorem chart_separate {z : R.space} (v : x ∈ imageOpen a₀ ⊤) (w : z ∈ imageOpen a₀ ⊤)
    (e : ∀ j, R.germValue x (chartGerm a₀ x v j) =
      R.germValue z (chartGerm a₀ z w j)) : x = z := by
  obtain ⟨p,_,hp⟩ := v
  change a₀.val.base p = x at hp
  subst x
  obtain ⟨q,_,hq⟩ := w
  change a₀.val.base q = z at hq
  subst z
  apply congrArg a₀.val.base
  apply Subtype.ext
  funext j
  exact (chart_value a₀ p j).symm.trans ((e j).trans (chart_value a₀ q j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
