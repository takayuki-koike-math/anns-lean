module

public import ANNS.ChapterIII.MarkedLiftRoute

/-! # ANNS III.2.71–72. Comparison of the remaining high order sets over the base -/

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
variable {K : Set R.space}
variable {q : L ⟶ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}

theorem locus_iso_image (u : L ≅ T) (v : P = E.pull u.hom) (n : ℕ) :
    u.hom.val.base '' locus P.ideal n = locus E.ideal n := by
  let _ := iso_open u
  rw [v]
  change u.hom.val.base '' locus (extendIdeal u.hom E.ideal) n = _
  rw [locus_open,image_preimage_eq_of_subset]
  rw [show range u.hom.val.base = univ from (underlyingHomeo u).surjective.range_eq]
  exact subset_univ _

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem projected (e : L ≅ M.ideal.object)
    (v : P = (C.pull M.ideal.inclusionMap).pull e.hom) :
    (e.hom ≫ M.ideal.inclusionMap).val.base '' locus P.ideal (factorial (n+1)) =
      locus A.ideal (n+1) := by
  rw [← c.image,← locus_iso_image e v,image_image]
  rfl

theorem lift_image (p : t.Unrestricted)
    (f : t.Follow (C.pull M.ideal.inclusionMap) (factorial (n+1)) P) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧
        π.val.base '' locus D.ideal (n+1) =
          M.ideal.inclusionMap.val.base '' (q.val.base '' locus P.ideal (factorial (n+1))) := by
  obtain ⟨T,π,r,D,N,E,u,h,d,m,w,j,y⟩ := c.lift_sequence p f
  refine ⟨T,π,r,D,h,d,?_⟩
  rw [← (c.tail m d w).projected u y,image_image,image_image]
  change ((u.hom ≫ N.ideal.inclusionMap) ≫ π).val.base '' _ = _
  rw [Category.assoc,j]
  rfl

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
