module

public import ANNS.ChapterII.LocalScalarsForms
public import ANNS.ChapterII.LocalDRForgetCurrents

/-! # ANNS II.3.65–66, II.3.73. The same integration map compares the two resolutions after restriction of scalars. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.SubringCoeffs

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
variable (T : Subring ℂ)

def ordinaryCurrents (q : ℕ) :
    (sheafCohomology M (localValues M T).sheaf ⊤ q).obj (restricted T (flatSheaf c hc A)) ≃+
      Geometric c hc A K q :=
  (ordinary T (flatSheaf c hc A) q).symm.trans (example_3_65_currents c hc A O K q).toAddEquiv

theorem formula_85 (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryCurrents c hc A O K T q ((ordinaryForms c hc A T q).symm x) =
      formula85 c hc A O K q x := by
  let e := ordinary T (flatSheaf c hc A) q
  change example_3_65_currents c hc A O K q
    (e.symm (e ((example_3_65_forms c hc A q).symm x))) = _
  exact congrArg (example_3_65_currents c hc A O K q) (e.symm_apply_apply _)

def compactCurrents (q : ℕ) :
    (compactCohomology (localValues M T).sheaf q).obj (restricted T (flatSheaf c hc A)) ≃+
      CompactGeometric c hc A q :=
  (compact T (flatSheaf c hc A) q).symm.trans (example_3_73_currents c hc A O K q).toAddEquiv

theorem formula_73 (q : ℕ) (x : CompactDeRham c hc A q) :
    compactCurrents c hc A O K T q ((compactForms c hc A T q).symm x) =
      formula73 c hc A O K q x := by
  let e := compact T (flatSheaf c hc A) q
  change example_3_73_currents c hc A O K q
    (e.symm (e ((example_3_73_forms c hc A q).symm x))) = _
  exact congrArg (example_3_73_currents c hc A O K q) (e.symm_apply_apply _)

end ANNS.ChapterII.LocalDeRham.SubringCoeffs
