module

public import ANNS.ChapterIII.FiberPowerPullback

/-! # ANNS III.2.205. Compact-open topology detected on a fixed fibre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}
variable {m : ℕ}

theorem powerPull_open (A : Opens ℂ) (hm : 0 < m) :
    IsOpenMap (powerPull A hm).rangeRestrict := by
  let L := powerPull A hm
  let : CompleteSpace L.range := (powerPull_closed A hm).isComplete.completeSpace_coe
  let : IsUniformAddGroup L.range := L.range.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology L.range :=
    Topology.IsInducing.firstCountableTopology (f:=L.range.subtype) .subtypeVal
  let : ContinuousSMul ℝ L.range := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (Space (powerImage A hm)) :=
    (PolynormableSpace.withSeminorms ℂ _).toLocallyConvexSpace
  apply ANNS.FrechetOpen.isOpenMap_frechet (L.rangeRestrict.restrictScalars ℝ)
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def powerEquiv (A : Opens ℂ) (hm : 0 < m) :
    Space (powerImage A hm) ≃L[ℂ] (powerPull A hm).range := by
  let e := LinearEquiv.ofInjective (powerPull A hm).toLinearMap (powerPull_injective A hm)
  refine ⟨e,(powerPull A hm).rangeRestrict.continuous,?_⟩
  rw [continuous_def]
  intro U hU
  have eU : e.symm ⁻¹' U = (powerPull A hm).rangeRestrict '' U := by
    ext x
    constructor
    · exact fun h => ⟨e.symm x,h,e.apply_symm_apply x⟩
    rintro ⟨y,hy,rfl⟩
    change e.symm (e y) ∈ U
    rwa [e.symm_apply_apply]
  change IsOpen (e.symm ⁻¹' U)
  rw [eU]
  exact powerPull_open A hm U hU

theorem power_embedding (A : Opens ℂ) (hm : 0 < m) :
    Topology.IsEmbedding (powerPull A hm) :=
  Topology.IsEmbedding.subtypeVal.comp (powerEquiv A hm).toHomeomorph.isEmbedding

theorem composition_embedding (A : Opens ℂ) (hm : 0 < m) :
    Topology.IsEmbedding (fun f : Space (powerImage A hm) => values A (powerPull A hm f)) :=
  Topology.IsEmbedding.subtypeVal.comp (power_embedding A hm)

end ANNS.ChapterIII.FiberExpansion.Laurent

