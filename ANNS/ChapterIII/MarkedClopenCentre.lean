module

public import ANNS.ChapterIII.MarkedLiftCentre

/-! # ANNS III.2.71–72. Removing whole components of the contact hypersurface -/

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

theorem locus_pull_subset (π : T ⟶ R) (I : DefiningIdeal R) (n : ℕ) :
    π.val.base ⁻¹' locus I n ⊆ locus (extendIdeal π I) n := by
  intro y hy
  change (extendIdeal π I).atPoint y ≤ maximalIdeal (LocalRing T y) ^ n
  rw [extended_stalk]
  refine (Ideal.map_mono (show I.atPoint (π.val.base y) ≤
    maximalIdeal (LocalRing R (π.val.base y)) ^ n from hy)).trans ?_
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  apply Ideal.map_le_iff_le_comap.mpr
  let _ : IsLocalHom (Pullback.sharp π y) := π.val.prop y
  intro z hz hu
  exact hz (isUnit_of_map_unit (Pullback.sharp π y) _ hu)

theorem AlongCenter.away (e : AlongCenter A.ideal Z n) (t : Stage π Z) :
    π.val.base ⁻¹' (locus A.ideal n \ Z) ⊆ locus (A.up t e).ideal n := by
  intro y hy
  change (control π Z A.ideal n).atPoint y ≤ _
  rw [e.off A.finite t hy.2]
  exact locus_pull_subset π A.ideal n (show y ∈ π.val.base ⁻¹' locus A.ideal n from hy.1)

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem remove_open (t : Stage π Z) (a : AlongCenter A.ideal Z (n+1))
    (v : IsClosed (M.ideal.support \ Z)) :
    locus (A.up t a).ideal (n+1) = π.val.base ⁻¹' (locus A.ideal (n+1) \ Z) := by
  refine Subset.antisymm ?_ (a.away t)
  have g := (c.up t a).subset
  rw [← strict_equation c.manifold t c.equation,strict,
    (v.preimage π.val.base.hom.continuous).closure_eq] at g
  exact fun _ hy => ⟨a.locus_up c.manifold A.finite t hy,(g hy).2⟩

theorem full_centre (d : locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)) = univ) :
    locus A.ideal (n+1) = M.ideal.support := by
  rw [← c.image,d,image_univ,M.ideal.inclusion_range]

theorem clear_full (d : locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)) = univ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (t : Stage π M.ideal.support)
      (a : AlongCenter A.ideal M.ideal.support (n+1)), locus (A.up t a).ideal (n+1) = ∅ := by
  have H := c.equation.smooth c.manifold
  obtain ⟨T,π,t,_⟩ := RegularCenter.step c.manifold H c.dense
  have a := (centre_iff c.manifold A.finite H).mpr (c.full_centre d).ge
  refine ⟨T,π,t,a,?_⟩
  rw [c.remove_open t a (by simp),c.full_centre d]
  simp

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
