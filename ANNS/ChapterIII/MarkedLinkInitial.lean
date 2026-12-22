module

public import ANNS.ChapterIII.MarkedLinkTransport

/-! # ANNS III.2.71–72. Restriction of every ambient comparison to the marked hypersurface. -/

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

/-- The full family of marked identifications on the restriction contains
every identification induced by an ambient comparison. -/
theorem Linked.initial (a : Γ.Keeps M) (b : Γ.Keeps C) (w : Γ.Labels ℱ) :
    Linked Γ M (Comparisons.matching (C.pull M.ideal.inclusionMap)
      (inverse M.ideal.inclusionMap ℱ)) (𝟙 _) := by
  intro T L i j hi hj v p l r h k
  obtain ⟨u,u',hu,hu',e,e'⟩ := common_slices (a v)
  have hp : (M.pull i).ideal.Vanishes p := by
    apply (extend_matches M.ideal i p).mpr
    rw [← h]
    exact (M.ideal.kills_iff _).mp (ClosedEmbedding.kills_comp _)
  let t := (M.pull i).ideal.lift p hp
  have ht : t ≫ (M.pull i).ideal.inclusionMap = p := (M.pull i).ideal.lift_comp _ _
  refine ⟨_,u,u',t,hu,hu',?_,?_,?_,?_⟩
  · rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,e,e',FiniteIdeal.pull_comp,
      FiniteIdeal.pull_comp,b v]
  · funext x
    change (u ≫ M.ideal.inclusionMap).val.base ⁻¹' ℱ x =
      (u' ≫ M.ideal.inclusionMap).val.base ⁻¹' ℱ x
    rw [e,e']
    exact congrArg (fun X : Set T.space => (M.pull i).ideal.inclusionMap.val.base ⁻¹' X) (w x v)
  · apply (cancel_mono M.ideal.inclusionMap).mp
    rw [Category.comp_id,Category.assoc,e,← Category.assoc,ht,h]
  · apply (cancel_mono M.ideal.inclusionMap).mp
    rw [Category.comp_id,Category.assoc,e',← Category.assoc,ht,k]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
