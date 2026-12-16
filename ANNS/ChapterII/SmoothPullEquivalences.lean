module

public import ANNS.ChapterII.SmoothPullCech

/-! # ANNS II.3.65, II.3.73, II.3.83. Transport the contractible-inverse-image criterion of I.8.42 to sheaf and Čech cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Pull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {f : N ⟶ M} (P : FlatMaps.Along c d f)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


variable (h : ∀ U : Opens M, ContractibleSpace U → ContractibleSpace (pre f U))

include h in
theorem ordinary_bijective (q : ℕ) : Function.Bijective (ordinaryH P hc hd A D hf q) := by
  let i := NativeOpenFlat.topCohomologyEquiv c hc A q
  let j := NativeOpenFlat.topCohomologyEquiv d hd D q
  have e : ⇑(ordinaryH P hc hd A D hf q) ∘ i = j ∘ P.onTop hc hd A D hf q :=
    funext (onTop P hc hd A D hf q)
  exact (Function.Bijective.of_comp_iff _ i.bijective).mp
    (e.symm ▸ j.bijective.comp (P.topEquiv hc hd A D hf h q).bijective)

include h in
theorem sheaf_bijective (q : ℕ) : Function.Bijective (pullSheaf f (parallel P hc hd A D hf) q) := by
  let i := example_3_83 c hc A q
  let j := example_3_83 d hd D q
  have e : ⇑(ordinaryH P hc hd A D hf q) ∘ i = j ∘ pullSheaf f (parallel P hc hd A D hf) q :=
    funext (ordinary P hc hd A D hf q)
  have he := (ordinary_bijective P hc hd A D hf h q).comp i.bijective
  rw [e] at he
  exact (Function.Bijective.of_comp_iff' j.bijective _).mp he

include h in
theorem cech_bijective (q : ℕ) : Function.Bijective (pullGlobal f (parallel P hc hd A D hf) q) := by
  let i := example_3_83_cech c hc A q
  let j := example_3_83_cech d hd D q
  have e : ⇑(ordinaryH P hc hd A D hf q) ∘ i = j ∘ pullGlobal f (parallel P hc hd A D hf) q :=
    funext (global_cech P hc hd A D hf q)
  have he := (ordinary_bijective P hc hd A D hf h q).comp i.bijective
  rw [e] at he
  exact (Function.Bijective.of_comp_iff' j.bijective _).mp he

end ANNS.ChapterII.LocalDeRham.Pull
