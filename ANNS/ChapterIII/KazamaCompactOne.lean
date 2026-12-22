module

public import ANNS.ChapterIII.KazamaCompactZero

/-! # ANNS III.2.199. The quotient of holomorphic sections with the compact-open topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1070000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

include c in
theorem boundary_cont :
    let _ := sectionTop A hu (firstRegion A hu U)
    let _ := sectionTop A hu (secondRegion A hu U)
    let _ := sectionTop A hu (intersection A hu U)
    Continuous (boundary A hu U) := by
  let _ := sectionTop A hu (firstRegion A hu U)
  let _ := sectionTop A hu (secondRegion A hu U)
  let _ := sectionTop A hu (intersection A hu U)
  apply (overlapTop A hu c).toHomeomorph.isEmbedding.continuous_iff.mpr
  exact ((differential A (c hu)).continuous.comp (piecesTop A hu U).continuous).congr
    fun f => (boundary_chart A hu c f).symm

theorem connecting_quotient :
    let _ := sectionTop A hu (intersection A hu U)
    let _ := oneTopology A hu c
    IsQuotientMap (connecting A hu U) := by
  let _ := sectionTop A hu (intersection A hu U)
  let _ := oneTopology A hu c
  have h := (quotient_cochains A hu c).comp (overlapTop A hu c).toHomeomorph.isQuotientMap
  have e : representOne A hu c ∘ (overlapTop A hu c).toHomeomorph = connecting A hu U :=
    funext (representOne_overlap A hu c)
  rwa [e] at h

theorem one_coinduced :
    oneTopology A hu c = @TopologicalSpace.coinduced _ _
      (connecting A hu U) (sectionTop A hu (intersection A hu U)) := by
  let _ := sectionTop A hu (intersection A hu U)
  let _ := oneTopology A hu c
  exact (connecting_quotient A hu c).isCoinducing.eq_coinduced

/-- Two sections over the intersection represent the same class precisely
    when their difference is the difference of two chart sections. -/
theorem equal_classes (f g : O A hu (intersection A hu U)) :
    connecting A hu U f = connecting A hu U g ↔
      ∃ b : chartPair A hu U, boundary A hu U b = f - g := by
  change _ ↔ f - g ∈ LinearMap.range (boundary A hu U)
  rw [connecting_kernel,LinearMap.mem_ker,map_sub,sub_eq_zero]

theorem exact_sections (U : Opens ℂ) :
    LinearMap.range (pairMap A hu U) = LinearMap.ker (boundary A hu U) := by
  ext f
  constructor
  · rintro ⟨s,rfl⟩
    exact pair_matches A hu s
  exact glue_pair A hu f

include c in
theorem pair_embedding :
    let _ := sectionTop A hu (domain A hu U)
    let _ := sectionTop A hu (firstRegion A hu U)
    let _ := sectionTop A hu (secondRegion A hu U)
    IsEmbedding (pairMap A hu U) := by
  let _ := sectionTop A hu (domain A hu U)
  let _ := sectionTop A hu (firstRegion A hu U)
  let _ := sectionTop A hu (secondRegion A hu U)
  have h : IsEmbedding (Subtype.val ∘ (cyclesTop A hu c).toHomeomorph) :=
    IsEmbedding.subtypeVal.comp (cyclesTop A hu c).toHomeomorph.isEmbedding
  have e : (piecesTop A hu U).symm.toHomeomorph ∘
      (Subtype.val ∘ (cyclesTop A hu c).toHomeomorph) = pairMap A hu U :=
    funext fun f => (pieces A hu U).symm_apply_apply _
  have k := (piecesTop A hu U).symm.toHomeomorph.isEmbedding.comp h
  rwa [e] at k

end ANNS.ChapterIII.Kazama.Suspension

