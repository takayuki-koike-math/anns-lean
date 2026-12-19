module

public import ANNS.ChapterIII.DolbeaultLFStages
public import ANNS.ChapterIII.DolbeaultContinuousD

/-! # ANNS III.2.115. Support-preserving maps and the continuous compact Dolbeault differential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open ANNS.LocallyConvexFinal ANNS
variable [T2Space X]

variable (K : CompactExhaustion X) {D : Cover P} (L : CompactExhaustion X)
    {p' q' : ℕ} (f : C.Global p q →L[ℂ] D.Global p' q')
    (hf : ∀ M : Compacts X, ∀ v ∈ C.fixed p q M, f v ∈ D.fixed p' q' M)

def compactMap : C.LF p q K →L[ℂ] D.LF p' q' L := by
  let g : C.LF p q K →ₗ[ℂ] D.LF p' q' L :=
    (((f.comp (C.into p q K)).toLinearMap).codRestrict (D.compact p' q') fun v ↦ by
      obtain ⟨M,hm⟩ := v.property
      exact ⟨M,hf M v.val hm⟩)
  refine ⟨g,(C.lf_continuous_iff p q K g).mpr ?_⟩
  intro j
  obtain ⟨k,hk⟩ := L.exists_superset_of_isCompact (K.isCompact j)
  let u : C.Stage p q K j →L[ℂ] D.Stage p' q' L k :=
    (f.comp (C.Stage p q K j).subtypeL).codRestrict _ fun v ↦
      D.fixed_mono p' q' (stageSet K j) (stageSet L k) hk (hf _ _ v.property)
  exact (D.insertStage p' q' L k).continuous.comp u.continuous

def differentialC : C.LF p q K →L[ℂ] C.LF p (q+1) K :=
  C.compactMap p q K K (C.differential p q) fun M v hv ↦ by
    change P.restrictForm p q (show outside M ≤ ⊤ from le_top) (C.readForm p q v) = 0 at hv
    change P.dbar (outside M) p q
      (P.restrictForm p q (show outside M ≤ ⊤ from le_top) (C.readForm p q v)) = 0
    rw [hv,map_zero]

theorem differentialC_sq :
    (C.differentialC p (q+1) K).comp (C.differentialC p q K) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact Subtype.ext (P.dbar_square (C.readForm p q v.val))

theorem differentialC_forget (v : C.LF p q K) :
    C.into p (q+1) K (C.differentialC p q K v) = C.differential p q (C.into p q K v) := rfl

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
