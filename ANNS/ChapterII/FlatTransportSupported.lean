module

public import ANNS.ChapterII.LocalDRAbelianForms
public import ANNS.ChapterII.FlatTransportParallel

/-! # ANNS II.3.65, II.3.73, II.3.83. The comparison for compactly supported abelian cohomology commutes with changes of local system. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
variable [T2Space M] [SigmaCompactSpace M]

open OrderedCech
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough
local notation "AHc" => AbelianSupports.H (Supports.compact M)

theorem parallel_supported (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    (AHc q).map (parallel P hc hd A D).hom (parallelCompact c hc A q x) =
      parallelCompact d hd D q ((Hc M q).map (coefficient P hc hd A D) x) := by
  have h := AbelianSupports.via_natural (Supports.compact M)
    (flatSheaf c hc A) (parallelIso c hc A) (flatSheaf d hd D) (parallelIso d hd D)
    (coefficient P hc hd A D) (parallel P hc hd A D).hom (parallel_square P hc hd A D) q x
  exact h

theorem compact_abelian (q : ℕ) (x : (AHc q).obj (Parallel.sheaf c hc A)) :
    compactH P hc hd A D q (example_3_73_abelian c hc A q x) =
      example_3_73_abelian d hd D q ((AHc q).map (parallel P hc hd A D).hom x) := by
  obtain ⟨y,rfl⟩ := (parallelCompact c hc A q).surjective x
  rw [parallel_supported,example_3_73_abelian,example_3_73_abelian,
    AddEquiv.trans_apply,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  exact compact P hc hd A D q y

end ANNS.ChapterII.LocalDeRham.Change
