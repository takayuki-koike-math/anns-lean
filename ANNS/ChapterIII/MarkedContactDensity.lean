module

public import ANNS.ChapterIII.MarkedFullCurve

/-! # ANNS III.2.71–72. Local separation of full and thin parts of the contact hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {W : Set M.ideal.object.space}
variable {K : Set R.space}
open Dimension

theorem inclusion_off (M : FiniteIdeal R) (Z : Set R.space) :
    M.ideal.inclusionMap.val.base '' (M.ideal.inclusionMap.val.base ⁻¹' Z)ᶜ =
      M.ideal.support \ Z := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨M.ideal.inclusion_range.le (mem_range_self y),hy⟩
  rintro ⟨hx,hz⟩
  obtain ⟨y,rfl⟩ := M.ideal.inclusion_range.ge hx
  exact ⟨y,hz,rfl⟩

theorem outside_open_part (M : FiniteIdeal R) (Z : Set R.space) :
    M.ideal.support \ M.ideal.inclusionMap.val.base ''
      interior (M.ideal.inclusionMap.val.base ⁻¹' Z) ⊆ closure (M.ideal.support \ Z) := by
  rintro x ⟨hx,hz⟩
  obtain ⟨y,rfl⟩ := M.ideal.inclusion_range.ge hx
  have v : y ∈ closure (M.ideal.inclusionMap.val.base ⁻¹' Z)ᶜ := by
    rw [closure_compl]
    exact fun hy => hz ⟨y,hy,rfl⟩
  rw [M.ideal.presentation.closed.isEmbedding.closure_eq_preimage_closure_image,
    inclusion_off] at v
  exact v

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem dense_restriction (v : M.ideal.support ⊆
    closure (M.ideal.support \ locus A.ideal (n+1))) :
    Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ := by
  apply dense_support c.space (n := factorial (n+1))
  rw [c.trace]
  intro x
  rw [M.ideal.presentation.closed.isEmbedding.closure_eq_preimage_closure_image,inclusion_off]
  exact v (M.ideal.inclusion_range.le (mem_range_self x))

theorem thin_on (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (v : ∀ x ∈ range i.val.base, x ∈ M.ideal.support →
      x ∈ closure (M.ideal.support \ locus A.ideal (n+1))) :
    Dense ((C.pull i).pull (M.pull i).ideal.inclusionMap).ideal.supportᶜ := by
  apply (c.restrict i).dense_restriction
  rw [A.locus_pull,show (M.pull i).ideal.support = i.val.base ⁻¹' M.ideal.support
    from extend_support i _,← preimage_sdiff,
    ← (embedding i).isOpenMap.preimage_closure_eq_closure_preimage i.val.base.hom.continuous]
  exact fun x hx => v _ (mem_range_self x) hx

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
