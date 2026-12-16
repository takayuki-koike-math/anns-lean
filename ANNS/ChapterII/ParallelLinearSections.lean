module

public import ANNS.ChapterII.ParallelLinearOpen
public import ANNS.ChapterII.LocalDRPullCoefficients
public import ANNS.ChapterII.LocalDRParallel

/-! # ANNS II.3.65, II.3.73, II.3.83. Induced morphism of the local systems of parallel sections. -/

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


def diagram : Diagram.Along f (forms c hc A) (forms d hd D) where
  onOpen n U := P.pull hc hd A D hf (U := U) (V := pre f U) (fun _ h ↦ h) n
  res n _ U i s := (P.pull_restrict hc hd A D hf (U := U) (V := pre f U) (p := n)
    (fun _ h ↦ h) (fun _ h ↦ h) i (Comparison.BaseMap.mono f i) s).symm
  comm n U s := P.pull_d hc hd A D hf (U := U) (V := pre f U) (fun _ h ↦ h) n s

def parallel : Parallel.sheaf c hc A ⟶ (push f).obj (Parallel.sheaf d hd D) :=
  (parallelIso c hc A).inv ≫ (diagram P hc hd A D hf).coefficient ≫
    (push f).map (parallelIso d hd D).hom

theorem parallel_square :
    (parallelIso c hc A).hom ≫ parallel P hc hd A D hf =
      (diagram P hc hd A D hf).coefficient ≫ (push f).map (parallelIso d hd D).hom := by
  unfold parallel
  rw [Iso.hom_inv_id_assoc]

theorem parallel_apply (U : Opens M) (z : Parallel.sectionGroup c hc A U) :
    (show Parallel.sectionGroup d hd D (pre f U) from
      (parallel P hc hd A D hf).hom.app (op U) z).val =
        P.pull hc hd A D hf (U := U) (V := pre f U) (fun _ h ↦ h) 0 z.val := by
  obtain ⟨s,rfl⟩ := (parallelSections c hc A U).surjective z
  let φ := diagram P hc hd A D hf
  change (parallelSections d hd D (pre f U)
    (φ.onFlat U ((parallelSections c hc A U).symm (parallelSections c hc A U s)))).val = _
  rw [AddEquiv.symm_apply_apply]
  exact φ.onFlat_value U s

def onOpen (U : Opens M) (s : Parallel.sectionGroup c hc A U) :
    Parallel.sectionGroup d hd D (pre f U) :=
  (parallel P hc hd A D hf).hom.app (op U) s

theorem onOpen_eval {U : Opens M} (s : Parallel.sectionGroup c hc A U)
    {y : N} (hy : y ∈ pre f U) (v : Fin 0 → TangentSpace 𝓘(ℝ,F) y) :
    (onOpen P hc hd A D hf U s).val.val y v =
      P.val y (show Fin r → ℂ from s.val.val (f y) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y ∘ v)) := by
  unfold onOpen
  rw [parallel_apply]
  exact P.pull_eval hc hd A D hf (fun _ h ↦ h) s.val hy v

end ANNS.ChapterII.LocalDeRham.LinearPull
