module

public import ANNS.ChapterII.FlatSignGood
public import ANNS.ChapterII.LocalDRCechScalar
public import ANNS.ChapterII.PrimitiveSheaf

/-! # ANNS II.3.82–84. A frame of the line gives the same comparison on the underlying sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.ScalarDescent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] 
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)


open OrderedCech.Parallel

def constantToParallel :
    GX M ℂ ≅ sheaf c hc A :=
  (constantIso M).symm ≪≫ (Underlying.forgetAb (Coeff M)).mapIso
    (identityFrameIso c hc A ht) ≪≫ parallelIso c hc A

theorem comparison_frame (m : ℕ) (x : (H M m).obj (constants M)) :
    Sheaf.H.map (constantToParallel c hc A ht).hom m (constantCohomology M m x) =
      parallelCohomology c hc A m ((H M m).map (identityFrameIso c hc A ht).hom x) := by
  let f := identityFrameIso c hc A ht
  have e : (constantIso M).hom ≫ (constantToParallel c hc A ht).hom =
      (Underlying.forgetAb (Coeff M)).map f.hom ≫ (parallelIso c hc A).hom := by
    simp [constantToParallel, f]
  exact CechSign.via_map (M := constants M) (N := flatSheaf c hc A) (n := m)
    (constantIso M) (parallelIso c hc A) f.hom (constantToParallel c hc A ht).hom e x

theorem frame_formula (m : ℕ) (z : Hs (GX M ℂ) m) :
    example_3_83 c hc A m (Sheaf.H.map (constantToParallel c hc A ht).hom m z) =
      frameOrdinary c hc A (identityFrame c hc A ht) m ((constantCohomology M m).symm z) := by
  obtain ⟨x,rfl⟩ := (constantCohomology M m).surjective z
  rw [comparison_frame,example_3_83_sections,AddEquiv.symm_apply_apply]
  rfl

theorem constant_value (W : Opens M) (f : (locallyConstant M ℂ).group W)
    (z : ℂ) (h : ∀ x, f.val x = z) :
    (((constantToParallel c hc A ht).hom.hom.app (op W) f :
      sectionGroup c hc A W)).val =
      NativeIdentityFlat.constantForm c hc A ht W (fun _ ↦ z) := by
  have he := (identityFrame c hc A ht).map_const W ((constantSections W).symm f) z h
  refine he.trans ?_
  change z • (NativeIdentityFlat.constantCycles c hc A ht W 1).val = _
  have hh := (NativeIdentityFlat.constantCycles c hc A ht W).map_smul z (1 : Fin 1 → ℂ)
  rw [show z • (1 : Fin 1 → ℂ) = (fun _ ↦ z) by ext; simp] at hh
  exact (congrArg Subtype.val hh).symm

end ANNS.ChapterII.LocalDeRham.ScalarDescent
