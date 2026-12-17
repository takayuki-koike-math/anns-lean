module

public import ANNS.ChapterIII.DbarKernel

/-! # ANNS III.1, p.365. Closed bounded sets are compact by I.6.41 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 735000
set_option synthInstance.maxHeartbeats 65000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

attribute [local instance] loc

open SmoothFunctions Topology Bornology

theorem montel_kernel (K : CompactCover (V : Set (H n))) (hK : K.CoversLocally)
    {B : Set (analyticKernel K)} (hc : IsClosed B) (hb : IsVonNBounded ℂ B) :
    IsCompact B := by
  have he : IsClosedEmbedding ((analyticKernel K).subtype : analyticKernel K → Space V.isOpen K) :=
    (kernel_closed K hK).isClosedEmbedding_subtypeVal
  exact he.isEmbedding.isCompact_iff.mpr (isCompact_of_closed_bounded V.isOpen K hK
    (he.isClosedMap _ hc) (hb.image (analyticKernel K).subtypeL))

theorem montel {B : Set (AlgebraOn V)} (hc : IsClosed B) (hb : IsVonNBounded ℂ B) :
    IsCompact B := by
  let K := openCompactCover V.isOpen
  have hK : K.CoversLocally := openCompactCover_locally V.isOpen
  let L := (kernelEquiv K hK).symm
  apply L.toHomeomorph.isEmbedding.isCompact_iff.mpr
  exact montel_kernel K hK (L.toHomeomorph.isClosedMap _ hc) (IsVonNBounded.image
    (E := AlgebraOn V) (F := analyticKernel K) (σ := RingHom.id ℂ) (s := B)
    hb L.toContinuousLinearMap)

theorem montel_bounded {B : Set (AlgebraOn V)} (hb : IsVonNBounded ℂ B) :
    IsCompact (closure B) := by
  let : MetrizableSpace (AlgebraOn V) := compactAlgebra_metrizable V
  exact montel isClosed_closure
    (IsVonNBounded.closure (E := AlgebraOn V) (𝕜 := ℂ) (a := B) hb)

theorem subsequence {u : ℕ → AlgebraOn V} (h : IsVonNBounded ℂ (range u)) :
    ∃ f : AlgebraOn V, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 f) := by
  let : MetrizableSpace (AlgebraOn V) := compactAlgebra_metrizable V
  obtain ⟨f,_,φ,hφ,hl⟩ := (montel_bounded h).tendsto_subseq
    (fun j ↦ subset_closure (mem_range_self (f := u) j))
  exact ⟨f,φ,hφ,hl⟩

end ANNS.ChapterIII.Holomorphic
