module

public import ANNS.ChapterIII.MarkedClosedTransform

/-! # ANNS III.2.71–72. Blowing up an ambient centre chosen inside a smooth hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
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

theorem inside_ambient (M : FiniteIdeal R) (W : Set M.ideal.object.space) :
    M.ideal.inclusionMap.val.base '' W ⊆ M.ideal.support :=
  (image_subset_range _ _).trans M.ideal.inclusion_range.le

theorem inside_preimage (M : FiniteIdeal R) (W : Set M.ideal.object.space) :
    M.ideal.inclusionMap.val.base ⁻¹' (M.ideal.inclusionMap.val.base '' W) = W :=
  preimage_image_eq W M.ideal.presentation.closed.injective

theorem SimpleEquation.induced (g : IsComplexManifold R) (e : SimpleEquation M)
    (w : Smooth M.ideal.object W) (hw : Dense Wᶜ)
    (b : Stage π (M.ideal.inclusionMap.val.base '' W))
    (u : AlongCenter M.ideal (M.ideal.inclusionMap.val.base '' W) 1) :
    ∃ q : (M.up b u).ideal.object ⟶ M.ideal.object,
      q ≫ M.ideal.inclusionMap = (M.up b u).ideal.inclusionMap ≫ π ∧ Stage q W := by
  have H := e.manifold g
  have v := restrict_center b.over (RegularCenter.universal b) M.ideal.presentation
    M.ideal.inclusion_range (example_2_31_i H) (Components.manifold_reduced H)
    (e.smooth g).1 (inside_ambient M W) (by rwa [preimage_compl,inside_preimage])
  dsimp only at v
  rw [strict_equation g b e u,(e.up b g u).reduced (RegularCenter.manifold g b),
    inside_preimage] at v
  obtain ⟨q,hq,ho,hb⟩ := v
  exact ⟨q,hq,.universal ho w hb⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
