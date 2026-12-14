module

public import ANNS.ChapterI.FlatNativeGlobalFrame

/-! # Agreement of the native smooth flat frame with the Cousin trivialization

The native fiberwise linear equivalences and the original glued-space
homeomorphism are the same map. In particular the smooth sections already
constructed are exactly the flat sections obtained from covering theory.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (c : Cocycle ι X G) (hc : c.IsFlat)

theorem nativeFlatEquiv_eq_flatHomeomorph (z : Bundle.TotalSpace F (c.NativeFiber (F := F) hc)) :
    c.flatHomeomorph hc (c.nativeTotalHomeomorph hc z)=(z.proj,c.nativeFlatEquiv hc z.proj z.snd) := by
  rcases z with ⟨x,v⟩
  let i := (c.cover x).choose
  have hx : x ∈ c.U i := (c.cover x).choose_spec
  have he : c.chartLift (F := F) i (⟨x,hx⟩,v)=c.nativeTotalHomeomorph hc ⟨x,v⟩ := by
    rw [c.chartLift_formula]
    have hh : c.transition i i x • (show F from v)=(show F from v) := by
      rw [c.transition_self i hx,one_smul]
    exact congrArg (fun w : F ↦ (⟨x,w⟩ : c.TotalSpace (F := F))) hh
  rw [← he,c.flatHomeomorph_chart (F := F) hc i ⟨x,hx⟩ v]
  rfl

def nativeFlatHomeomorph : Bundle.TotalSpace F (c.NativeFiber (F := F) hc) ≃ₜ X × F :=
  (c.nativeTotalHomeomorph hc).trans (c.flatHomeomorph hc)

theorem nativeFlatHomeomorph_apply (z : Bundle.TotalSpace F (c.NativeFiber (F := F) hc)) :
    c.nativeFlatHomeomorph hc z=(z.proj,c.nativeFlatEquiv hc z.proj z.snd) :=
  c.nativeFlatEquiv_eq_flatHomeomorph hc z

theorem nativeFlatHomeomorph_symm_apply (x : X) (v : F) :
    (c.nativeFlatHomeomorph hc).symm (x,v)=⟨x,(c.nativeFlatEquiv hc x).symm v⟩ := by
  apply (c.nativeFlatHomeomorph hc).injective
  rw [(c.nativeFlatHomeomorph hc).apply_symm_apply,c.nativeFlatHomeomorph_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem nativeFlatSection_eq_flatSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (v : F) (x : X) :
    c.nativeTotalHomeomorph hc ⟨x,c.nativeFlatSection (E := E) hc v x⟩=c.flatSection hc v x := by
  apply (c.flatHomeomorph hc).injective
  rw [c.nativeFlatEquiv_eq_flatHomeomorph]
  change (x,c.nativeFlatEquiv hc x ((c.nativeFlatEquiv hc x).symm v))=
    c.flatHomeomorph hc ((c.flatHomeomorph hc).symm (x,v))
  simp only [ContinuousLinearEquiv.apply_symm_apply,Homeomorph.apply_symm_apply]

end ANNS.CousinData.Cocycle
