module

public import ANNS.ChapterII.FlatTransportCoherence
public import ANNS.ChapterII.LocalDRExhaustion

/-! # ANNS II.3.65, II.3.73, II.3.83. Transport of current cohomology, with independently chosen orientations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {n : ℕ} [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart) (K K' : CompactExhaustion M)

/-- The two orientations and the auxiliary exhaustions may vary. These are
maps on cohomology, normalized by the comparison with differential forms. -/
def ordinaryCurrents (q : ℕ) :
    Geometric c hc A K q ≃ₗ[ℂ] Geometric d hd D K' q :=
  (formula85 c hc A O K q).symm.trans
    ((ordinaryH P hc hd A D q).trans (formula85 d hd D O' K' q))

theorem ordinary_formula (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryCurrents P hc hd A D O O' K K' q (formula85 c hc A O K q x) =
      formula85 d hd D O' K' q (ordinaryH P hc hd A D q x) := by
  rw [ordinaryCurrents,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem ordinary_currents (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    ordinaryCurrents P hc hd A D O O' K K' q (example_3_65_currents c hc A O K q x) =
      example_3_65_currents d hd D O' K' q ((H M q).map (coefficient P hc hd A D) x) := by
  have h := ordinary_formula P hc hd A D O O' K K' q (example_3_65_forms c hc A q x)
  rw [ordinary] at h
  rw [formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
  exact h

def compactCurrents (q : ℕ) :
    CompactGeometric c hc A q ≃ₗ[ℂ] CompactGeometric d hd D q :=
  (formula73 c hc A O K q).symm.trans
    ((compactH P hc hd A D q).trans (formula73 d hd D O' K' q))

theorem compact_formula (q : ℕ) (x : CompactDeRham c hc A q) :
    compactCurrents P hc hd A D O O' K K' q (formula73 c hc A O K q x) =
      formula73 d hd D O' K' q (compactH P hc hd A D q x) := by
  rw [compactCurrents,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem compact_currents (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    compactCurrents P hc hd A D O O' K K' q (example_3_73_currents c hc A O K q x) =
      example_3_73_currents d hd D O' K' q ((Hc M q).map (coefficient P hc hd A D) x) := by
  have h := compact_formula P hc hd A D O O' K K' q (example_3_73_forms c hc A q x)
  rw [compact] at h
  rw [formula73,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    formula73,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
  exact h

end ANNS.ChapterII.LocalDeRham.Change
