module

public import ANNS.ChapterIII.MonomialAxisArrange

/-! # ANNS III.2.71–72. Analyticity and exact codimension of coordinate intersections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

theorem Boundary.intersection (b : Boundary D) (C : Finset ι) :
    AnalyticSubset R (stratum D C) := by
  induction C using Finset.induction_on with
  | empty =>
    intro p
    refine ⟨⊤,trivial,0,Fin.elim0,fun q => ?_⟩
    simp [stratum]
  | @insert i C _ ih =>
    have he : stratum D (insert i C) = D i ∩ stratum D C := by
      ext y
      simp [stratum]
    rw [he,Branches.analytic_all]
    intro p
    exact Branches.Analytic.inf b.space (Branches.analytic_all.mp (b.analytic i) p)
      (Branches.analytic_all.mp ih p)

theorem smooth_from_form (a : Form R Z x m (n+1)) :
    SmoothLocus.At R Z x m ∧ Codimension.atPoint R Z x = n+1 := by
  obtain ⟨⟨P⟩,_⟩ := factors m n
  let _ := coordinates_open P a
  have ht := affine_manifold (n+1)
  have hu := affine_manifold m
  have hz := point_smooth (example_2_31_i ht) (originPoint n)
  let z := (coordinates P a).val.base a.center
  have hp : P.right.val.base z = originPoint n := by
    change a.center ∈ (coordinates P a).val.base ⁻¹' axis P
    rw [← coordinates_set P a]
    exact (a.equation a.center).mpr (by rw [a.zero]; rfl)
  obtain ⟨k,hk⟩ := hz.2 _ (show P.right.val.base z ∈ ({originPoint n} : Set (affine (n+1)).space) from hp)
  have hk' : k = 0 := by
    have hq := hk.dimension
    rw [hp,point_dimension] at hq
    exact_mod_cast hq.symm
  subst k
  have h₁ := P.fiber_dimension (example_2_31_i hu) (Components.manifold_reduced hu)
    (example_2_31_i ht) hz.1 (x := z) (model_pure _ (P.left.val.base z)) hk
  have h₂ : SmoothLocus.At R Z x m := by
    rw [← a.here,SmoothLocus.open_iff a.map,coordinates_set P a,
      ← SmoothLocus.open_iff (coordinates P a)]
    exact h₁
  refine ⟨h₂,?_⟩
  rw [atPoint_eq (Dimension.smooth a.dimension) h₂.dimension]
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
