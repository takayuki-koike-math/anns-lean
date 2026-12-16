module

public import ANNS.ChapterII.FlatSignEdge
public import ANNS.ChapterII.PrimitiveRepresentatives

/-! # ANNS II.3.83–84. Degree one with arbitrary flat coefficients. Correct a weighted primitive by a section on the union. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.Cover

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open NativeCechForms NativeCechFlat LocalDeRham
open OrderedCech.Comparison OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {κ : Type} (U : κ → Opens M)

def Simultaneous (a : Form c hc A U) (z : Cycle c hc A U) (f : Cochain A U 0 0) : Prop :=
  differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val ∧
  z.val.val = -coboundary A U 0 0 f

theorem simultaneous_total (a : Form c hc A U) (z : Cycle c hc A U)
    (f : Cochain A U 0 0) (hf : Simultaneous c hc A U a z f) :
    globalGeneralTotalEquiv c hc A U 1 (formClass c hc A U a) =
      Descent.totalClass c hc A U 1 (parallelTotalCycle c hc A U 1 z) := by
  rw [formClass,globalGeneralTotal_classOf]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk (parallelTotalCycle c hc A U 1 z)
  apply (Submodule.Quotient.eq _).mpr
  let C := fun p q ↦ Cochain A U q p
  exact ⟨⟨FirstQuadrant.single C 0 0 f, FirstQuadrant.single_diagonal C 0 0 f⟩,
    Subtype.ext (total_formula c hc A U a f hf.1 z hf.2)⟩

theorem total_iff (a : Form c hc A U) (z : Cycle c hc A U) :
    globalGeneralTotalEquiv c hc A U 1 (formClass c hc A U a) =
        Descent.totalClass c hc A U 1 (parallelTotalCycle c hc A U 1 z) ↔
      ∃ f : Cochain A U 0 0, Simultaneous c hc A U a z f := by
  constructor
  · intro h
    let w := weighted c hc A U z
    let b := glued c hc A U z
    have hb : Simultaneous c hc A U b z w :=
      ⟨weighted_d _ _ _ _ _,weighted_delta _ _ _ _ _⟩
    have e := (globalGeneralTotalEquiv c hc A U 1).injective
      (h.trans (simultaneous_total c hc A U b z w hb).symm)
    obtain ⟨v,hv⟩ := (Submodule.Quotient.eq _).mp e
    have h' : Open.d A (c.nativePrimalConnection hc A) (ambient U) 0 v = a.val - b.val :=
      congrArg (fun r : Form c hc A U ↦ r.val) hv
    refine ⟨w + augmentation A U 0 v,?_,?_⟩
    · rw [map_add,hb.1,augmentation_d,h',map_sub]
      abel
    · rw [map_add,augmentation_closed,add_zero,hb.2]
  · rintro ⟨f,hf⟩
    exact simultaneous_total c hc A U a z f hf

end ANNS.ChapterII.Primitive.Cover
