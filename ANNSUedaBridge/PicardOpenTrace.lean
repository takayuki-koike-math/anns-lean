module

public import ANNSUedaBridge.PicardTraceNaturality
public import ANNS.ChapterIII.ComplexLocalCompact

/-! # ANNS IV.6.9. The Picard group on each neighborhood and restriction of classes -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.SteinLimit
open FormalPrinciple.Change
open Function Set
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 5300
set_option Elab.async false

open Descent FramePullback
attribute [local instance] OpenLift.incl_open
variable {R : LocRingSpC} {U V : Opens R.space}

/-- Cohomology of the ambient sheaf of units, evaluated on the open set. -/
abbrev ambientUnits (R : LocRingSpC) := units R.space.toRingedSpace
abbrev localH (V : Opens R.space) := Along.ambient (ambientUnits R) V 1

def openUnits (V : Opens R.space) :
    Trace.inv (X := R.space.toTopCat) (V : Set R.space) (ambientUnits R) ≅
    units (R.restrict V).space.toRingedSpace := by
  let i := R.inclusion V
  have e : ∀ y, IsIso ((under i).hom.stalkMap y) :=
    fun y => inferInstanceAs (IsIso (i.val.toHom.stalkMap y))
  have := unitsIsoOfStalk (under i) e
  exact asIso (unitComparison (under i))

def openTheta (r : IsComplexSpace R) (V : Opens R.space) :
    localH (R := R) V ≃+
      Hs (Trace.inv (X := R.space.toTopCat) (V : Set R.space) (ambientUnits R)) 1 := by
  let _ := r.hausdorff
  let _ := r.countable
  let _ := remark_2_30 r
  let _ : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  exact AddEquiv.ofBijective _ (Along.theta_bijective (X := R.space.toTopCat) V (ambientUnits R) 1)

/-- Comparison on one open set, in the ambient Ext convention of II.3.112. -/
def fromOpenH (r : IsComplexSpace R) (V : Opens R.space) :
    localH (R := R) V ≃+ Class (R := R) V :=
  (openTheta r V).trans ((changeCoefficients (openUnits (R := R) V) 1).trans
    (derived (R.restrict V).space.toRingedSpace).symm)

theorem fromOpenH_apply (r : IsComplexSpace R) (x : localH (R := R) V) :
    derived (R.restrict V).space.toRingedSpace (fromOpenH r V x) =
      Sheaf.H.map (unitComparison (under (R.inclusion V))) 1
        (Along.theta (Z := (V : Set R.space)) (V := V) (Set.Subset.refl _) (ambientUnits R) 1 x) :=
  (derived (R.restrict V).space.toRingedSpace).apply_symm_apply _

theorem fromOpenH_nest (r : IsComplexSpace R) (i : U ≤ V) (x : localH (R := R) V) :
    pull (nest (R := R) i) (fromOpenH r V x) =
      fromOpenH r U (Along.restriction i x) := by
  apply (derived (R.restrict U).space.toRingedSpace).injective
  rw [pull,derived_natural,fromOpenH_apply,fromOpenH_apply]
  have e : (under (nest (R := R) i)).hom.base =
      inner (X := R.space.toTopCat) (Z := (U : Set R.space)) (D := V) i :=
    TopCat.ext (nest_apply i)
  have q := units_comp (under (nest (R := R) i)) (under (R.inclusion V))
    (under (R.inclusion U)) (congrArg under (nest_comp i))
  exact (restrict_along (X := R.space.toTopCat) (Z := (U : Set R.space))
    (D := V) (V := V) i (Set.Subset.refl _) (onUnits (under (R.inclusion V)))
    (onUnits (under (R.inclusion U))) e (onUnits (under (nest i))) q x).trans
    (congrArg (Sheaf.H.map (unitComparison (under (R.inclusion U))) 1)
      (Along.theta_res (Z := (U : Set R.space)) (Set.Subset.refl _) i i x).symm)

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
