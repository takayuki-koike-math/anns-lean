module

public import ANNS.ChapterIII.MarkedSliceChangeOpen

/-! # ANNS III.2.71–72. Coefficient data, boundary labels, order loci and prescribed points on two slices. -/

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
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

variable {c : EquationChange A C B M H₁ ℱ x}
attribute [local instance] SliceChange.lOpen SliceChange.rOpen
variable {u : M.ideal.object.space} {v : H₁.ideal.object.space}

namespace SliceChange
variable (s : SliceChange c)

theorem coeff : (C.pull M.ideal.inclusionMap).pull s.left =
    (C.pull H₁.ideal.inclusionMap).pull s.right := by
  rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,s.lComp,s.rComp,
    FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,c.coeff]

theorem labels :
    inverse s.left (inverse M.ideal.inclusionMap ℱ) =
      inverse s.right (inverse H₁.ideal.inclusionMap ℱ) := by
  funext j
  change (s.left ≫ M.ideal.inclusionMap).val.base ⁻¹' ℱ j =
    (s.right ≫ H₁.ideal.inclusionMap).val.base ⁻¹' ℱ j
  rw [s.lComp,s.rComp]
  exact congrArg (fun V : Set c.space.space =>
    (M.pull c.left).ideal.inclusionMap.val.base ⁻¹' V) (congrFun c.labels j)

theorem order (d : ℕ) :
    s.left.val.base ⁻¹' locus (C.pull M.ideal.inclusionMap).ideal d =
      s.right.val.base ⁻¹' locus (C.pull H₁.ideal.inclusionMap).ideal d := by
  rw [← FiniteIdeal.locus_pull,← FiniteIdeal.locus_pull,s.coeff]

theorem through (hu : M.ideal.inclusionMap.val.base u = x)
    (hv : H₁.ideal.inclusionMap.val.base v = x) :
    ∃ z, s.left.val.base z = u ∧ s.right.val.base z = v := by
  have hx : c.center ∈ (M.pull c.left).ideal.support := by
    rw [FiniteIdeal.support_pull,mem_preimage,c.lPoint,← hu]
    exact (show M.ideal.base from u).property
  let z : (M.pull c.left).ideal.object.space := ⟨c.center,hx⟩
  refine ⟨z,?_,?_⟩
  · apply Subtype.ext
    change (s.left ≫ M.ideal.inclusionMap).val.base z = M.ideal.inclusionMap.val.base u
    rw [s.lComp,hu]
    exact c.lPoint
  · apply Subtype.ext
    change (s.right ≫ H₁.ideal.inclusionMap).val.base z = H₁.ideal.inclusionMap.val.base v
    rw [s.rComp,hv]
    exact c.rPoint

end SliceChange

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
