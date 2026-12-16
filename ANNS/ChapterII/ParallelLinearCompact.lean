module

public import ANNS.ChapterII.ParallelLinearForms
public import ANNS.ChapterII.LocalDRPullFamily
public import ANNS.ChapterII.LocalDRAbelianForms

/-! # ANNS II.3.65, II.3.73, II.3.83. Proper pullback and compact supports for rectangular coefficient maps. -/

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
open scoped ContDiff Manifold

variable {J L B C : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N C}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)]
    [DistribMulAction C (Fin s → ℂ)] [SMulCommClass C ℂ (Fin s → ℂ)]
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M} (P : Rect.Hom c d f r s)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


variable (hf' : IsProperMap f)

def compactForms (q : ℕ) : Forms.compact A q →ₗ[ℂ] Forms.compact D q where
  toFun s := ⟨globalForms P hc hd A D hf q s.val,(Forms.mem_compact D q _).mpr
    ((hf'.isCompact_preimage ((Forms.mem_compact A q s.val).mp s.property)).of_isClosed_subset
      isClosed_closure (global_support P hc hd A D hf q s.val))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem compactForms_d (p : ℕ) (η : Forms.compact A p) :
    compactForms P hc hd A D hf hf' (p+1) (compactD c hc A p η) =
      compactD d hd D p (compactForms P hc hd A D hf hf' p η) := by
  apply Subtype.ext
  rw [compactD_val]
  change globalForms P hc hd A D hf (p+1) (compactD c hc A p η).val =
    FlatPrimalDeRham.d d hd D p (globalForms P hc hd A D hf p η.val)
  rw [compactD_val,globalForms_d]

def compactH (q : ℕ) : CompactDeRham c hc A q →ₗ[ℂ] CompactDeRham d hd D q :=
  @NonnegativeCohomology.cohomologyMap
    (fun p ↦ ↥(Forms.compact A p)) (fun p ↦ ↥(Forms.compact D p))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (compactD c hc A) (compactD_square c hc A)
    (compactD d hd D) (compactD_square d hd D)
    (compactForms P hc hd A D hf hf') (compactForms_d P hc hd A D hf hf') q

open SheafModules.AbelianSupports

theorem compact_square (q : ℕ) (x : (forms c hc A).CompactCohomology q) :
    compactH P hc hd A D hf hf' q (compactFormComparison c hc A q x) =
      compactFormComparison d hd D q ((diagram P hc hd A D hf).inducedSupport (pulls_compact f hf') q x) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem compact (q : ℕ) (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A)) :
    compactH P hc hd A D hf hf' q (example_3_73_abelian c hc A q x) =
      example_3_73_abelian d hd D q
        (supportedPull f (pulls_compact f hf') (parallel P hc hd A D hf) q x) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  let φ := diagram P hc hd A D hf
  have e := φ.family_natural (parallelIso c hc A) (parallelIso d hd D)
    (parallel P hc hd A D hf) (parallel_square P hc hd A D hf)
    (forms_primitives c hc A) (forms_primitives d hd D)
    (pulls_compact f hf') (Supports.compact_enlarges (X := M)) (Supports.compact_enlarges (X := N)) q x
  let z := Realized.familyComparison (forms c hc A) (forms_primitives c hc A)
    (parallelIso c hc A) (Supports.compact M) (Supports.compact_enlarges (X := M)) q x
  have w := compact_square P hc hd A D hf hf' q z
  have k := congrArg (compactFormComparison d hd D q) e.symm
  exact w.trans k

end ANNS.ChapterII.LocalDeRham.LinearPull
