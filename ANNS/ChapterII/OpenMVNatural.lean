module

public import ANNS.ChapterII.OpenMVRestriction

/-! # ANNS II.3.65–67. Cohomological restriction, including the map from the ordinary comparison in II.3.65. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


theorem local_surj (U : Opens X) (q : ℕ) :
    Function.Surjective (D.localRepresentative k U q) := by
  intro y
  obtain ⟨x,hx⟩ := D.openClass_surjective U q (D.localCompare k U q y)
  exact ⟨x,(D.localCompare k U q).injective ((D.local_class k U q x).trans hx)⟩

theorem global_surj (q : ℕ) : Function.Surjective (D.globalRepresentative k q) := by
  intro y
  obtain ⟨x,hx⟩ := D.openClass_surjective ⊤ q (D.ordinary k q y)
  exact ⟨x,(D.ordinary k q).injective ((D.global_class k q x).trans hx)⟩

abbrev localRes (i : V ≤ U) (q : ℕ) :
    (OpenH U q).obj F →ₗ[ℂ] (OpenH V q).obj F :=
  ((toComplex X).map ((OpenDerived.restrict (Coeff X) i q).app F)).hom

abbrev globalRes (V : Opens X) (q : ℕ) :
    (H X q).obj F →ₗ[ℂ] (OpenH V q).obj F :=
  ((toComplex X).map ((OpenDerived.restrictGlobal (Coeff X) V q).app F)).hom

theorem local_restrict (i : V ≤ U) (q : ℕ) (x : (OpenH U q).obj F) :
    D.localCompare k V q (localRes i q x) =
      D.openRestrict i q (D.localCompare k U q x) := by
  obtain ⟨s,rfl⟩ := D.local_surj k U q x
  rw [local_class,openRestrict_class,← D.local_class k V]
  exact congrArg (D.localCompare k V q) (D.local_restrict_rep k i q s)

theorem global_restrict (V : Opens X) (q : ℕ) (x : (H X q).obj F) :
    D.localCompare k V q (globalRes V q x) = D.openRestrict le_top q (D.ordinary k q x) := by
  obtain ⟨s,rfl⟩ := D.global_surj k q x
  rw [global_class,openRestrict_class,← D.local_class k V]
  exact congrArg (D.localCompare k V q) (D.global_restrict_rep k V q s)

theorem localCompare_eq (U : Opens X) (q : ℕ) (x : (OpenH U q).obj F) :
    D.localCompare k U q x =
      (D.openModel U).compare (D.squareOpen U) (D.eval_acyclic k U) q
        ((OpenDerived.localIso (Coeff X) U q).inv.app F x) := by
  unfold localCompare
  rw [localModel,OpenDerived.model_canonical _ _ _ _ (D.eval_acyclic k U)]
  rfl

end ANNS.ChapterII.LocalDeRham.Diagram
