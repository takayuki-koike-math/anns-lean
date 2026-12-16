module

public import ANNS.ChapterII.FlatTransportCompact

/-! # ANNS II.3.65, II.3.73, II.3.83. Naturality of the two acyclic-resolution identifications for flat coefficient changes. -/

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

omit [T2Space M] [SigmaCompactSpace M] in
theorem ordinary_square (q : ℕ) (x : (forms c hc A).Cohomology q) :
    ordinaryH P hc hd A D q (NativeOpenFlat.topCohomologyEquiv c hc A q x) =
      NativeOpenFlat.topCohomologyEquiv d hd D q ((morphism P hc hd A D).induced q x) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem ordinary (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    ordinaryH P hc hd A D q (example_3_65_forms c hc A q x) =
      example_3_65_forms d hd D q ((H M q).map (coefficient P hc hd A D) x) := by
  let φ := morphism P hc hd A D
  have e := φ.ordinary_map (forms_resolution c hc A) (forms_resolution d hd D)
    φ.onKernel φ.onKernel_ι.symm q x
  exact (ordinary_square P hc hd A D q _).trans (congrArg (NativeOpenFlat.topCohomologyEquiv d hd D q) e.symm)

theorem compact_square (q : ℕ) (x : (forms c hc A).CompactCohomology q) :
    compactH P hc hd A D q (compactFormComparison c hc A q x) =
      compactFormComparison d hd D q ((morphism P hc hd A D).inducedCompact q x) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem compact (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    compactH P hc hd A D q (example_3_73_forms c hc A q x) =
      example_3_73_forms d hd D q ((Hc M q).map (coefficient P hc hd A D) x) := by
  let φ := morphism P hc hd A D
  have e := φ.compact_map (forms_resolution c hc A) (forms_resolution d hd D)
    φ.onKernel φ.onKernel_ι.symm q x
  exact (compact_square P hc hd A D q _).trans (congrArg (compactFormComparison d hd D q) e.symm)

end ANNS.ChapterII.LocalDeRham.Change
