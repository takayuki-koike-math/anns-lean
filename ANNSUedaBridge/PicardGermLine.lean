module

public import ANNSUedaBridge.PicardGermCompletion
public import ANNSUedaBridge.FormalTensorProposition
public import ANNS.ChapterIII.LocallyFreeCoherence

/-! # ANNS IV.6.9. Completion of an invertible module on the model -/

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

open FormalSpace (object ambient inclusionMap)
open FormalSpace.Completed (sheaf tensorHom tensor_isIso)
open FramePullback Descent
variable (A : ANM)

/-- Take the germ of a Picard class represented on the entire model. -/
def modelClass : ComparisonLine.Pic A.X →+ neighborhoodPic A :=
  (germ (f := A.radical.inclusionMap) (U := ⊤) (Set.subset_univ _)).comp
    (pull (A.X.inclusion ⊤))

theorem rho_model (p : ComparisonLine.Pic A.X) :
    rho A (modelClass A p) = picMap (ambient A.I) p := by
  have h : A.support ⊆ ((⊤ : Opens A.X.space) : Set A.X.space) := Set.subset_univ _
  refine (rho_germ A h (pull (A.X.inclusion ⊤) p)).trans ?_
  rw [← pull_comp,formalOver_comp]
  rfl

variable {M : Modules.Mod A.X.space.toRingedSpace}

/-- The natural tensor comparison of IV.2.19 specializes to invertible sheaves. -/
def completedLineIso (l : Modules.Invertible M) :
    (Modules.inverse (ambient A.I)).obj M ≅ sheaf A.I M := by
  have h : Coherence.Coherent M :=
    Coherence.coherent_of_finite_locally_free A.complex.coherent l.finite
  have : IsIso (tensorHom A.I M) := tensor_isIso A.complex A.coherent h
  exact asIso (tensorHom A.I M)

theorem completedLine (l : Modules.Invertible M) :
    Modules.Invertible (sheaf A.I M) :=
  RankDescent.rank_of_iso (completedLineIso A l).symm (invertible (ambient A.I) l)

/-- The image of a line on the model is the class of its inverse-limit completion. -/
theorem rho_completed (l : Modules.Invertible M) :
    rho A (modelClass A (lineClass M l)) =
      lineClass (sheaf A.I M) (completedLine A l) := by
  rw [rho_model,picMap_apply]
  exact (class_eq_iff _ _).mpr ⟨completedLineIso A l⟩

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
