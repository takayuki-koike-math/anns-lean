module

public import ANNS.ChapterII.FlatSequenceOrdinary
public import ANNS.ChapterII.CechGlobalBoundary

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Compute the de Rham connecting class from any Čech lift, after refining once if needed. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open TopCat.Presheaf
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

variable {J L B C : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M C}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
variable {K T : Type} [Group T] [TopologicalSpace T] {e : CousinData.Cocycle K M T}
    {t : ℕ} [DistribMulAction T (Fin t → ℂ)] [SMulCommClass T ℂ (Fin t → ℂ)]
    [ContinuousSMul T (Fin t → ℂ)]
    (Q : Rect.Hom d e id s t) (he : e.IsFlat)
    (Z : SmoothBundle.AdaptedCenters (E := E) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))
    (h : FiberwiseExact P Q)

open OrderedCech.Comparison
local notation "PS₁" => Parallel.sheaf c hc A
local notation "PS₂" => Parallel.sheaf d hd D
local notation "PS₃" => Parallel.sheaf e he Z
variable {ι : Type} {U : ι → Opens M} {q : ℕ}

theorem boundary_lift (hu : iSup U = ⊤) (z : Comparison.A PS₃ U q)
    (hz : Comparison.d PS₃ U q z = 0)
    (b : Comparison.A PS₂ U q) (hb : cm U (coefficient Q hd he D Z) q b = z)
    (a : Comparison.A PS₁ U (q+1)) (ha : Comparison.d PS₁ U (q+1) a = 0)
    (e' : cm U (coefficient P hc hd A D) (q+1) a = Comparison.d PS₂ U q b) :
    boundary P hc hd A D Q he Z h q (example_3_83 e he Z q (kappa PS₃ q hu (cl z hz))) =
      example_3_83 c hc A (q+1) (kappa PS₁ (q+1) hu (cl a ha)) := by
  rw [boundary_comparison]
  exact congrArg (example_3_83 c hc A (q+1))
    (Comparison.boundary_lift (short_exact P hc hd A D Q he Z h) hu z hz b hb a ha e').symm

theorem boundary_cech [ParacompactSpace M] (q : ℕ) (z : Global PS₃ q) :
    boundary P hc hd A D Q he Z h q (example_3_83_cech e he Z q z) =
      example_3_83_cech c hc A (q+1) (globalBoundary (short_exact P hc hd A D Q he Z h) q z) := by
  rw [example_3_83_compare,example_3_83_compare,boundary_comparison]
  exact congrArg (example_3_83 c hc A (q+1))
    (globalBoundary_apply (short_exact P hc hd A D Q he Z h) q z).symm

theorem boundary_refinement (hu : iSup U = ⊤) (z : Comparison.A PS₃ U q)
    (hz : Comparison.d PS₃ U q z = 0) :
    ∃ (κ : Type) (V : κ → Opens M) (hv : iSup V = ⊤) (r : Refinement U V)
      (b : Comparison.A PS₂ V q) (a : Comparison.A PS₁ V (q+1))
      (ha : Comparison.d PS₁ V (q+1) a = 0),
      cm V (coefficient Q hd he D Z) q b = OrderedCech.pull (PS₃).obj r q z ∧
      cm V (coefficient P hc hd A D) (q+1) a = Comparison.d PS₂ V q b ∧
      boundary P hc hd A D Q he Z h q (example_3_83 e he Z q (kappa PS₃ q hu (cl z hz))) =
        example_3_83 c hc A (q+1) (kappa PS₁ (q+1) hv (cl a ha)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨κ,V,hv,r,b,a,ha,hb,e',g⟩ :=
    globalBoundary_compute (short_exact P hc hd A D Q he Z h) hu z hz
  refine ⟨κ,V,hv,r,b,a,ha,hb,e',?_⟩
  rw [← example_3_83_leg,← example_3_83_leg,boundary_cech]
  exact congrArg (example_3_83_cech c hc A (q+1)) g

end ANNS.ChapterII.LocalDeRham.LinearPull
