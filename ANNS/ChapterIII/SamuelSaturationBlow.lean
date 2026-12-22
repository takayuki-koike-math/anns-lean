module

public import ANNS.ChapterIII.SamuelSaturationOutside

/-! # ANNS III.2.71–72. Density off all past exceptional sets after another blowup -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {e u : LocalRing R x} 
open Reduction

theorem strict_density (p : Over π Z)
    (d : closure (W₀ \ Z₀) = W₀) :
    closure (strict π Z W₀ \ π.val.base ⁻¹' (Z₀ ∪ Z)) = strict π Z W₀ := by
  refine Subset.antisymm (closure_minimal sdiff_subset (by rw [strict]; exact isClosed_closure)) ?_
  let V := strict π Z W₀ \ π.val.base ⁻¹' (Z₀ ∪ Z)
  change closure (π.val.base ⁻¹' (W₀ \ Z)) ⊆ closure V
  refine closure_minimal ?_ isClosed_closure
  intro y hy
  let i := Modification.incl π p.analytic
  let _ := p.open_comp
  let z : (T.restrict (above π p.analytic)).space := ⟨y,hy.2⟩
  have t : z ∈ closure ((i ≫ π).val.base ⁻¹' (W₀ \ Z₀)) := by
    rw [← (embedding (i ≫ π)).isOpenMap.preimage_closure_eq_closure_preimage
      (i ≫ π).val.base.hom.continuous,d]
    exact hy.1
  have a : (i ≫ π).val.base ⁻¹' (W₀ \ Z₀) ⊆ i.val.base ⁻¹' V := by
    intro q hq
    exact ⟨subset_closure (show i.val.base q ∈ π.val.base ⁻¹' (W₀ \ Z) from
      ⟨hq.1,q.property⟩),fun f => f.elim hq.2 q.property⟩
  exact (embedding i).continuous.closure_preimage_subset V (closure_mono a t)

theorem StrictData.blow (a : StrictData A B M) (b : Stage π Z) (h : IsComplexManifold R) :
    StrictData (A.pull π) (B.properTransform b) (M.pull π * (Route.blow b).exceptionalProduct h) := by
  refine ⟨B.proper_reduced b,(FiniteIdeal.pull_le π a.inside).trans ?_,fun _ => a.over_outside b h,?_⟩
  · apply FiniteIdeal.le_reduced_of_support (B.proper_reduced b)
    rw [B.support_pull]
    exact B.proper_inside b
  rw [B.proper_support,FiniteIdeal.support_mul,FiniteIdeal.support_pull,Route.exceptional_blow,
    exceptional_support b,← preimage_union]
  exact strict_density b.over a.dense

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
