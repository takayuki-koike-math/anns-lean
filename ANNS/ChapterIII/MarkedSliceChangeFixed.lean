module

public import ANNS.ChapterIII.MarkedSliceChangeData

/-! # ANNS III.2.71–72. Ambient equality on every subset of the final cosupport. -/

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

theorem EquationChange.matched (c : EquationChange A C B M H₁ ℱ x)
    (w : Z ⊆ B.ideal.support) :
    c.left.val.base ⁻¹' Z = c.right.val.base ⁻¹' Z ∧
    Set.EqOn c.left.val.base c.right.val.base (c.left.val.base ⁻¹' Z) := by
  have v := c.same_preimage w
  refine ⟨v,?_⟩
  rw [v]
  exact c.equal_on w

namespace SliceChange
variable (s : SliceChange c)

theorem matched (w : Z ⊆ B.ideal.support) :
    s.left.val.base ⁻¹' (M.ideal.inclusionMap.val.base ⁻¹' Z) =
      s.right.val.base ⁻¹' (H₁.ideal.inclusionMap.val.base ⁻¹' Z) ∧
    Set.EqOn (s.left ≫ M.ideal.inclusionMap).val.base (s.right ≫ H₁.ideal.inclusionMap).val.base
      (s.left.val.base ⁻¹' (M.ideal.inclusionMap.val.base ⁻¹' Z)) := by
  change (s.left ≫ M.ideal.inclusionMap).val.base ⁻¹' Z =
    (s.right ≫ H₁.ideal.inclusionMap).val.base ⁻¹' Z ∧ Set.EqOn _ _
      ((s.left ≫ M.ideal.inclusionMap).val.base ⁻¹' Z)
  rw [s.lComp,s.rComp]
  obtain ⟨e,f⟩ := c.matched w
  exact ⟨congrArg (fun V : Set c.space.space =>
    (M.pull c.left).ideal.inclusionMap.val.base ⁻¹' V) e,
    fun z hz => @f ((M.pull c.left).ideal.inclusionMap.val.base z) hz⟩

theorem fixed (m : CoefficientTransform A n M C)
    (w : locus A.ideal (n+1) ⊆ B.ideal.support) :
    Set.EqOn (s.left ≫ M.ideal.inclusionMap).val.base (s.right ≫ H₁.ideal.inclusionMap).val.base
      (s.left.val.base ⁻¹' locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1))) := by
  rw [m.trace]
  exact (s.matched w).2

end SliceChange

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
