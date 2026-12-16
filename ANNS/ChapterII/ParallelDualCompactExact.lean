module

public import ANNS.ChapterII.ParallelDualAbelian
public import ANNS.ChapterII.FlatSequenceForget
public import ANNS.ChapterII.FlatSequenceCompactLinearBoundary
public import ANNS.ChapterII.FlatSequenceLinearBoundary

/-! # ANNS II.3.65, II.3.73, II.3.83. The long exact sequence for compactly supported currents with explicit coefficient maps. -/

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
    {n : ℕ}
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,(Fin n → ℝ)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
variable {K T : Type} [Group T] [TopologicalSpace T] {e : CousinData.Cocycle K M T}
    {t : ℕ} [DistribMulAction T (Fin t → ℂ)] [SMulCommClass T ℂ (Fin t → ℂ)]
    [ContinuousSMul T (Fin t → ℂ)]
    (Q : Rect.Hom d e id s t) (he : e.IsFlat)
    (Z : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))
    (h : FiberwiseExact P Q)
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart)
    (O'' : OrientedAtlasIntegral.OrientedCover Z.chart)
    (ho : SameOrientation hc hd A D) (ho' : SameOrientation hd he D Z)
    (R : CompactExhaustion M)
attribute [local instance] primalCyclesGroup primalCyclesModule
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096
attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4 currentInst5 currentInst6 currentInst7 currentInst8 currentInst9 currentInst10 currentInst11 currentInst12 currentInst13 currentInst14 currentInst15 currentInst16 currentInst17 currentInst18


def compactCurrentBoundary (q : ℕ) : CompactGeometric e he Z q →ₗ[ℂ] CompactGeometric c hc A (q+1) :=
  (formula73 c hc A O R (q+1)).toLinearMap.comp
    ((compactBoundaryLinear P hc hd A D Q he Z h q).comp
      (formula73 e he Z O'' R q).symm.toLinearMap)

theorem compact_current_boundary (q : ℕ) (x : CompactDeRham e he Z q) :
    compactCurrentBoundary P hc hd A D Q he Z h O O'' R q (formula73 e he Z O'' R q x) =
      formula73 c hc A O R (q+1) (compactBoundary P hc hd A D Q he Z h q x) := by
  simp only [compactCurrentBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

include O' ho ho' in
theorem compact_current_exact (q : ℕ) :
    Function.Exact (currentCompact P hc hd A D q) (currentCompact Q hd he D Z q) ∧
    Function.Exact (currentCompact Q hd he D Z q) (compactCurrentBoundary P hc hd A D Q he Z h O O'' R q) ∧
    Function.Exact (compactCurrentBoundary P hc hd A D Q he Z h O O'' R q) (currentCompact P hc hd A D (q+1)) := by
  obtain ⟨ha,hb,hc'⟩ := compact_exact P hc hd A D Q he Z h q
  let i := fun v ↦ (formula73 c hc A O R v).toAddEquiv
  let j := fun v ↦ (formula73 d hd D O' R v).toAddEquiv
  let k := fun v ↦ (formula73 e he Z O'' R v).toAddEquiv
  have f := compact_current_formula P hc hd A D O O' ho R R
  have g := compact_current_formula Q hd he D Z O' O'' ho' R R
  have u := compact_current_boundary P hc hd A D Q he Z h O O'' R q
  exact ⟨(transfer_exact (i q) (j q) (k q) (f q) (g q)).mpr ha,
    (transfer_exact (j q) (k q) (i (q+1)) (g q) u).mpr hb,
    (transfer_exact (k q) (i (q+1)) (j (q+1)) u (f (q+1))).mpr hc'⟩

end ANNS.ChapterII.LocalDeRham.LinearPull
