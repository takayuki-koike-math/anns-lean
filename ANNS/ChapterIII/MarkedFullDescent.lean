module

public import ANNS.ChapterIII.MarkedFullInduced

/-! # ANNS III.2.71–72. Lifting uniform stopping bounds in arbitrary dimension -/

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

theorem dense_locus (h : Dense A.ideal.supportᶜ) (hn : 0 < n) :
    Dense (locus A.ideal n)ᶜ :=
  h.mono (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))

theorem dense_support (g : IsComplexManifold R) (v : Dense (locus A.ideal n)ᶜ) :
    Dense A.ideal.supportᶜ := by
  have a : NonzeroOnComponents A.ideal := by
    intro x
    refine ⟨x,mem_connectedComponent,fun e => ?_⟩
    have o := interior_of_bot (A.ideal.finite_iff.mp A.finite x) e n
    obtain ⟨_,h,t⟩ := v.inter_nhds_nonempty (mem_interior_iff_mem_nhds.mp o)
    exact h t
  exact a.dense g A.finite

theorem preimage_square {q : L ⟶ S} {i : S ⟶ R} {j : L ⟶ T}
    (e : q ≫ i = j ≫ π) (K : Set R.space) :
    j.val.base ⁻¹' (π.val.base ⁻¹' K) = q.val.base ⁻¹' (i.val.base ⁻¹' K) := by
  change (j ≫ π).val.base ⁻¹' K = (q ≫ i).val.base ⁻¹' K
  rw [e]

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem full_bound (v : Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ)
    (g : FullBound (C.pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : FullBound A (n+1) K k := by
  induction k generalizing R with
  | zero =>
    rw [FullBound.zero_iff,← c.image,image_subset_iff,preimage_compl]
    exact FullBound.zero_iff.mp g
  | succ k ih =>
    rw [FullBound]
    intro T π b a
    obtain ⟨q,t,u,e,w⟩ := c.induced_full b a (dense_locus v (factorial_pos _))
    apply ih (c.up b a)
    · rw [w]
      exact u.dense (C.pull _).finite t v
    rw [w,preimage_square e]
    exact g.next t u

theorem bound_one (v : M.ideal.support ⊆ locus A.ideal (n+1)) :
    FullBound A (n+1) K 1 := by
  rw [FullBound]
  intro T π b a
  apply FullBound.zero_iff.mpr
  have e := v.antisymm c.subset
  rw [c.remove_open b a (by rw [e]; simp)]
  simp

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
