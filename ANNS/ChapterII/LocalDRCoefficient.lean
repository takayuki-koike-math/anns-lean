module

public import ANNS.ChapterII.LocalDRMap
public import ANNS.ChapterII.LocalDRFrame

/-! # ANNS II.3.65, II.3.73. Changing the coefficient sheaf on both ordinary and supported cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Diagram

variable {D B : Diagram E X}

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

namespace Morphism

variable (φ : D.Morphism B)


/-- The map of coefficient sheaves forced by the zeroth component. -/
def onKernel : D.H0 ⟶ B.H0 := kernel.lift _ φ.aug φ.aug_zero

theorem onKernel_ι : φ.onKernel ≫ B.ι = D.ι ≫ φ.map.f 0 :=
  kernel.lift_ι _ _ _

theorem onKernel_value (s : Sec (Coeff X) D.H0 U) :
    B.value (U := U) (φ.onKernel.val.app (op U) s) = (φ.f 0).component U (D.value s) := by
  exact congrArg (fun f : D.H0 ⟶ B.K.X 0 ↦ f.val.app (op U) s) φ.onKernel_ι

variable {A A' : SheafOfModules.{0} (Coeff X)} {a : A ⟶ D.K.X 0} {b : A' ⟶ B.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K b)
    (u : A ⟶ A') (hφ : a ≫ φ.map.f 0 = u ≫ b)

include hφ in
theorem ordinary_map (q : ℕ) (x : (H X q).obj A) :
    B.ordinary k q ((H X q).map u x) = φ.induced q (D.ordinary h q x) :=
  Model.map_natural (smooth_term_acyclic _ _ _ h) (smooth_term_acyclic _ _ _ k)
    φ.map u hφ D.sq B.sq φ.onSections φ.comm_top D.globalModel B.globalModel
    (fun _ _ ↦ rfl) q x

include hφ in
theorem compact_map (q : ℕ) (x : (Hc X q).obj A) :
    B.compactlySupported k q ((Hc X q).map u x) =
      φ.inducedCompact q (D.compactlySupported h q x) :=
  Model.map_natural (smooth_term_compact_acyclic _ _ _ h) (smooth_term_compact_acyclic _ _ _ k)
    φ.map u hφ D.sqc B.sqc φ.onCompact φ.comm_compact D.compactModel B.compactModel
    (fun _ _ ↦ rfl) q x

end Morphism
end Diagram

end ANNS.ChapterII.LocalDeRham
