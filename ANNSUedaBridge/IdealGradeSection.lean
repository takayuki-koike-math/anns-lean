module

public import ANNSUedaBridge.IdealGradeHypersurface

/-!
# ANNS IV.2.6, transport to the submanifold

The zeroth jet of the model marked by the vanishing ideal is the given
submanifold. On it the degree-n class is the restriction of the class
of the ideal multiplied by n.
-/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.SteinLimit.IdealGrade

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change
open JetStage FormalSpace.Completed
open FormalModules Cartier Cartier.Twist Descent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option Elab.async false

variable {R : LocRingSpC}

open Intersection
variable {I J : DefiningIdeal R}

private theorem over_eq (e : I = J) :
    (eqToIso (congrArg DefiningIdeal.object e)).hom ≫ J.inclusionMap =
      I.inclusionMap := by
  subst J
  simp

/-- For the first power the stalkwise construction recovers the ideal itself. -/
theorem thickZero (I : DefiningIdeal R) : thick I 0 = I := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [thick,power_at,pow_one]

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {C : ComplexGeometry.Atlas X} {Y : Set X} (j : IsSubmanifold C Y)

/-- Compare the zeroth jet with the actual closed submanifold over the ambient space. -/
def jetIso : j.atlas.object ≅ ((submodel j).jet 0).obj :=
  j.closedIso ≪≫ eqToIso (congrArg DefiningIdeal.object (thickZero (C.vanishing Y)).symm)

theorem jetIso_comp :
    (jetIso j).hom ≫ (submodel j).jetIn 0 = Atlas.morphism j.inclusion := by
  change (j.closedIso.hom ≫ (eqToIso (congrArg DefiningIdeal.object
    (thickZero (C.vanishing Y)).symm)).hom) ≫ (thick (C.vanishing Y) 0).inclusionMap = _
  rw [Category.assoc,over_eq (thickZero (C.vanishing Y)).symm]
  exact j.closedIso_comp

/-- The graded piece on the given atlas of the submanifold. -/
abbrev onSubmanifold (n : ℕ) : Sh j.atlas.object :=
  (baseChange (jetIso j).hom).obj (degree (submodel j) n)

variable {d : ℕ} (a : C.Pure (d+1)) (b : j.atlas.Pure d)

include a b

theorem submanifold_invertible (n : ℕ) :
    Modules.Invertible (onSubmanifold j n) :=
  FramePullback.invertible (Cartier.Pullback.ringed (jetIso j).hom)
    (degreeInvertible (A := submodel j) (submodel_invertible j a b) n)

theorem submanifold_class (n : ℕ) :
    lineClass _ (submanifold_invertible j a b n) =
      n • restrictLine (Atlas.morphism j.inclusion) (lineClass _ (submodel_invertible j a b)) := by
  refine (restrict_apply (jetIso j).hom
    (degreeInvertible (A := submodel j) (submodel_invertible j a b) n)).symm.trans ?_
  rw [degreeClass,map_nsmul,← restrict_comp,jetIso_comp]

/-- The tensor-power description on the atlas of the hypersurface itself. -/
theorem submanifold_tensor (n : ℕ) :
    Nonempty (onSubmanifold j n ≅ tensorPower (onSubmanifold j 1) n) := by
  apply (class_eq_iff (submanifold_invertible j a b n)
    (tensorInvertible (submanifold_invertible j a b 1) n)).mp
  rw [tensorClass (submanifold_invertible j a b 1),submanifold_class j a b n,
    submanifold_class j a b 1,one_smul]

/-- The effective divisor of the smooth hypersurface cuts out its vanishing ideal. -/
theorem submanifold_ideal :
    idealOf C.manifold (Adjunction.reduced (isHypersurface j a b)).effective =
      C.vanishing Y := by
  let h := isHypersurface j a b
  let D := Adjunction.reducedDivisor h
  have hr : Intersection.Reduced D := Adjunction.reduced h
  have hs : Weil.support D = Y := Adjunction.support_eq h
  change idealOf C.manifold hr.effective = C.vanishing Y
  apply DefiningIdeal.ext_stalk
  intro x
  by_cases hx : x ∈ Y
  · have hm : x ∈ Reduction.regularPart C.object (Weil.support D) := by
      rw [hs]
      exact SmoothLocus.regularPart_iff.mpr ⟨d,smoothAt j b hx⟩
    have hy : x ∈ Weil.support D := hs.ge hx
    rw [ideal_weight C.manifold hr.effective hm,hr.weight_eq hy,pow_one,hs,atlas_vanishing]
  · rw [DefiningIdeal.off_support _ (by rwa [ideal_support_eq,hs]),
      DefiningIdeal.off_support _ (by rwa [Atlas.vanishing_support j.analytic])]

theorem submanifold_ideal_class :
    lineClass _ (submodel_invertible j a b) =
      -CurveIndex.lineOf C.manifold (Adjunction.reducedDivisor (isHypersurface j a b)) := by
  let D := Adjunction.reducedDivisor (isHypersurface j a b)
  let hd : Intersection.Reduced D := Adjunction.reduced _
  change _ = -pic (ofWeil C.manifold D)
  rw [← pic_inv]
  apply (class_eq_iff _ (Cartier.Twist.rank _)).mpr
  exact ⟨eqToIso (congrArg DefiningIdeal.asModule (submanifold_ideal j a b).symm) ≪≫
    idealIso (Intersection.effective C.manifold hd.effective)⟩

end ANNS.ChapterIV.SteinLimit.IdealGrade
