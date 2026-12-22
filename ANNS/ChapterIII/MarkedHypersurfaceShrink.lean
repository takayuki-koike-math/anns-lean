module

public import ANNS.ChapterIII.MarkedHypersurfaceWindow

/-! # ANNS III.2.71–72. Lifting open restrictions while retaining every point of the ambient target. -/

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

theorem ContactLift.shrink (q : L ⟶ S) [LocallyRingedSpace.IsOpenImmersion q.val]
    (e : V₂ ⊆ range q.val.base)
    (v : ContactLift L (q.val.base ⁻¹' W) (P.pull q) m (q.val.base ⁻¹' V₂)) :
    ContactLift S W P m V₂ := by
  intro R A M C K n ι _ ℱ f hf em c b he hk hw
  obtain ⟨U,hU,a,j,hj,ha,eq⟩ := narrow_slice q (hk.trans (preimage_mono e))
  let i := inclusion R U
  apply AdaptedResolution.shrink i (by dsimp only [i]; rwa [OpenLift.incl_range])
  rw [preimage_union,← FiniteIdeal.support_pull,← selected_inverse]
  refine v j em (c.restrict i) (b.augmented_restrict i) ?_ (slice_preimage ha eq hk) ?_
  · rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,eq,← ha,
      FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,he]
  · rw [selected_inverse]
    exact slice_preimage ha eq hw

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
