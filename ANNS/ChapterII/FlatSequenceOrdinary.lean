module

public import ANNS.ChapterII.FlatSequenceShort
public import ANNS.ChapterII.FlatSequenceMap

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The long exact sequence for de Rham cohomology with parallel coefficients. -/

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

/-- Connecting morphism in de Rham cohomology for a short exact sequence of flat bundles. -/
def boundary (q : ℕ) :
    FlatPrimalDeRham.Cohomology e he Z q →+ FlatPrimalDeRham.Cohomology c hc A (q+1) :=
  (example_3_83 c hc A (q+1)).toAddMonoidHom.comp
    ((Comparison.connectingS (short_exact P hc hd A D Q he Z h) q).comp
      (example_3_83 e he Z q).symm.toAddMonoidHom)

theorem boundary_comparison (q : ℕ) (x : Comparison.Hs (Parallel.sheaf e he Z) q) :
    boundary P hc hd A D Q he Z h q (example_3_83 e he Z q x) =
      example_3_83 c hc A (q+1) (Comparison.connectingS (short_exact P hc hd A D Q he Z h) q x) :=
  congrArg (fun z ↦ example_3_83 c hc A (q+1)
    (Comparison.connectingS (short_exact P hc hd A D Q he Z h) q z))
    ((example_3_83 e he Z q).symm_apply_apply x)

theorem ordinary_exact (q : ℕ) :
    Function.Exact (map P hc hd A D q) (map Q hd he D Z q) ∧
    Function.Exact (map Q hd he D Z q) (boundary P hc hd A D Q he Z h q) ∧
    Function.Exact (boundary P hc hd A D Q he Z h q) (map P hc hd A D (q+1)) := by
  have hS := short_exact P hc hd A D Q he Z h
  have h₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₂'.{0} hS q)
  have h₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃'.{0} hS q (q+1) rfl)
  have h₃ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₁'.{0} hS q (q+1) rfl)
  exact ⟨(transfer_exact (example_3_83 c hc A q) (example_3_83 d hd D q)
      (example_3_83 e he Z q) (map_ordinary P hc hd A D q) (map_ordinary Q hd he D Z q)).mpr h₁,
    (transfer_exact (example_3_83 d hd D q) (example_3_83 e he Z q)
      (example_3_83 c hc A (q+1)) (map_ordinary Q hd he D Z q)
      (boundary_comparison P hc hd A D Q he Z h q)).mpr h₂,
    (transfer_exact (example_3_83 e he Z q) (example_3_83 c hc A (q+1))
      (example_3_83 d hd D (q+1)) (boundary_comparison P hc hd A D Q he Z h q)
      (map_ordinary P hc hd A D (q+1))).mpr h₃⟩

end ANNS.ChapterII.LocalDeRham.LinearPull
