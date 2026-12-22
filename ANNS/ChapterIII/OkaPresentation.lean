module

public import ANNS.ChapterIII.ThickMorphism
public import ANNS.ChapterIII.OkaReducedSpace
public import Oka.RingedChartPresentation

/-! # Presentation of an ANNS complex space as an analytic space with its original scalar map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence ThickModel
open Oka Oka.Grauert
open Oka.Transfer (pre pull)
variable {R T S : LocRingSpC}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) (r : Reduced T) (f : R ⟶ T)

/-- An immersion in a reduced model acts on the full (possibly nonreduced)
source, with target exactly the reduced functions of the ambient manifold. -/
def ambientMap :
    Grauert.Map (ThickModel.functions h) (ReducedFunctions.functions k r) f.val.base := by
  apply Grauert.Map.ofPull
  intro V s
  exact ⟨(ThickModel.projection R).hom.app (op (pre f.val.base V))
    (f.val.c.app (op V) s),fun x ↦
      (ThickModel.value_eq (R := R) (U := pre f.val.base V) x (f.val.c.app (op V) s) h).trans
        (LocRingSpC.remark_3_95 f (V := V) x s)⟩

def ambientLift : Layers.Lift (thickening h) (unthick (ReducedFunctions.functions k r))
    (ambientMap h k r f) where
  σ := Modules.mapRing (ThickModel.ringed f)
  square := by
    intro V a
    apply (ThickModel.functions h).ext
    intro x
    refine (ThickModel.value_eq (R := R) (U := pre f.val.base V) x
      (f.val.c.app (op V) a) h).trans ?_
    exact (LocRingSpC.remark_3_95 f (V := V) x a).trans
      ((ambientMap h k r f).ev a x).symm

theorem ambient_preserves :
    AnalyticChart.Preserves (ambientLift h k r f) R.scalar (ReducedFunctions.atlas k r).scalars := by
  rw [reduced_scalars]
  exact (AnalyticChart.preserves_iff _).mpr f.property

theorem compare_stalk (x : R.space) (s : LocalRing T (f.val.base x)) :
    RegularSequence.pullAt (ambientLift h k r f) x (forgetStalk T (f.val.base x) s) =
      forgetStalk R x (f.val.stalkMap x s) := by
  obtain ⟨V,hx,a,rfl⟩ := T.space.presheaf.exists_germ_eq s
  rw [forgetStalk_germ]
  refine (RegularSequence.pullAt_germ (ambientLift h k r f) x hx a).trans ?_
  exact (forgetStalk_germ (R := R) (x := x) (W := pre f.val.base V) hx
    (f.val.c.app (op V) a)).symm.trans (congrArg (forgetStalk R x)
      (PresheafedSpace.stalkMap_germ_apply f.val.toHom V x hx a).symm)

theorem ambient_onto (x : R.space) (a : Function.Surjective (f.val.stalkMap x)) :
    Function.Surjective (RegularSequence.pullAt (ambientLift h k r f) x) := by
  intro v
  obtain ⟨z,rfl⟩ := (forgetStalk R x).surjective v
  obtain ⟨s,rfl⟩ := a z
  exact ⟨_,compare_stalk h k r f x s⟩

include k r in
theorem presentation_at (x : R.space) (a : Function.Surjective (f.val.stalkMap x)) :
    AnalyticChart.PresentedAt (thickening h) R.scalar x :=
  ⟨_,_,_,ReducedFunctions.atlas k r,_,_,
    AnalyticChart.of_lift (ReducedFunctions.atlas k r) (ambientLift h k r f)
      (ambient_preserves h k r f) (ambient_onto h k r f x a)⟩

theorem openChart [i : LocallyRingedSpace.IsOpenImmersion f.val] :
    Grauert.Ringed.OpenChart (ThickModel.lift h k f).σ where
  embedding := i.base_open
  sections U b := (ConcreteCategory.isIso_iff_bijective (f.val.c.app (op U))).mp
    (PresheafedSpace.IsOpenImmersion.isIso_of_subset f.val.toHom U b)

theorem preserves : AnalyticChart.Preserves (ThickModel.lift h k f) R.scalar T.scalar :=
  (AnalyticChart.preserves_iff _).mpr f.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

