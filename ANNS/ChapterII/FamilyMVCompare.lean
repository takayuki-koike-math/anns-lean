module

public import ANNS.ChapterII.FamilyCompact
public import ANNS.ChapterII.SupportChangeCompare
public import ANNS.ChapterII.CompactMVFineComparison

/-! # ANNS II.3.73–74. Zero extension on supported representatives computes the maps of II.3.74. -/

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

open CompactMV
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

open HomologicalComplex

include k in
theorem fine_res : FineResolution (Coeff X) a :=
  ⟨(mono_iff_injective_stalkMap a).mpr k.mono,local_resolution_first _ k,
    local_resolution_exact _ k,fun i ↦ (D.w i).fine⟩

variable [LocallyCompactSpace X]

include k in
def relative (U : Opens X) (q : ℕ) :
    (Hs (withinOpen U) q).obj F ≃ₗ[ℂ] D.On U q :=
  D.supportComparison (withinOpen U) (enlarges U) k q

include k in
def relativeAdd (U : Opens X) (q : ℕ) :
    (groups (Coeff X) U q).obj F ≃+ D.On U q :=
  (D.relative k U q).toAddEquiv

theorem extend_relative (i : U ≤ V) (q : ℕ) (x : (groups (Coeff X) U q).obj F) :
    D.relativeAdd k V q (extendH (Coeff X) F i q x) =
      D.extend i q (D.relativeAdd k U q x) := by
  rw [extendH_eq]
  exact D.enlargeMap_apply (openInclusion i) k (enlarges U) (enlarges V) q x

theorem forget_relative (U : Opens X) (q : ℕ) (x : (groups (Coeff X) U q).obj F) :
    D.ordinary k q (LocalSequence.forgetSupport (Coeff X) F (withinOpen U) q x) =
      D.toOrdinary (withinOpen U) q (D.relativeAdd k U q x) := by
  rw [forgetSupport_eq]
  exact D.toOrdinary_apply (withinOpen U) (enlarges U) k q x

include k in
def connecting (h : U ⊔ V = ⊤) (q : ℕ) : D.On ⊤ q →+ D.On (U ⊓ V) (q+1) :=
  (D.relativeAdd k (U ⊓ V) (q+1)).toAddMonoidHom.comp
    ((CompactMV.boundary (Coeff X) F h q).hom.comp
      (D.relativeAdd k ⊤ q).symm.toAddMonoidHom)

theorem connecting_apply (h : U ⊔ V = ⊤) (q : ℕ) (x : (groups (Coeff X) ⊤ q).obj F) :
    D.connecting k h q (D.relativeAdd k ⊤ q x) =
      D.relativeAdd k (U ⊓ V) (q+1) (CompactMV.boundary (Coeff X) F h q x) := by
  change D.relativeAdd k _ _ (CompactMV.boundary (Coeff X) F h q
    ((D.relativeAdd k ⊤ q).symm (D.relativeAdd k ⊤ q x))) = _
  rw [AddEquiv.symm_apply_apply]

end ANNS.ChapterII.LocalDeRham.Diagram
