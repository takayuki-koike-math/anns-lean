module

public import ANNS.ChapterI.FlatLinearGroup

/-! # The simply connected flat trivialization on actual native fibers

The previously constructed locally constant gauge now gives continuous
linear equivalences on the actual native fibers. Both directions are
identified with the original local trivializations. Constant global-frame
vectors define actual smooth sections, not only smooth coordinate functions.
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
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]

def actionCLE (g : G) : F ≃L[ℂ] F where
  toLinearEquiv := DistribMulAction.toLinearEquiv ℂ F g
  continuous_toFun := continuous_const_smul g
  continuous_invFun := continuous_const_smul g⁻¹

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (c : Cocycle ι X G) (hc : c.IsFlat)

def nativeFlatEquiv (x : X) : c.NativeFiber (F := F) hc x ≃L[ℂ] F :=
  actionCLE (F := F) (c.flatGauge hc (c.cover x).choose x)

theorem flatGauge_mul_transition (i j : ι) (x : X) (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    c.flatGauge hc i x*c.transition i j x=c.flatGauge hc j x := by
  have h := congrArg (fun g : G ↦ g*c.flatGauge hc j x) (c.flatGauge_transition hc i j x hi hj)
  simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul] using h

theorem nativeFlatEquiv_localInverse (i : ι) {x : X} (hx : x ∈ c.U i) (v : F) :
    c.nativeFlatEquiv hc x (((c.flatVectorCore hc).localTriv i).symmL ℂ x v)=
      c.flatGauge hc i x • v := by
  rw [(c.flatVectorCore hc).localTriv_symmL hx]
  change c.flatGauge hc (c.cover x).choose x • (c.transition (c.cover x).choose i x • v)=_
  rw [← mul_smul,c.flatGauge_mul_transition hc _ i x (c.cover x).choose_spec hx]

theorem nativeFlatEquiv_coordinate (i : ι) {x : X} (hx : x ∈ c.U i) (v : F) :
    ((c.flatVectorCore hc).localTriv i).continuousLinearMapAt ℂ x ((c.nativeFlatEquiv hc x).symm v)=
      (c.flatGauge hc i x)⁻¹ • v := by
  rw [(c.flatVectorCore hc).localTriv_continuousLinearMapAt hx]
  change c.transition i (c.cover x).choose x • ((c.flatGauge hc (c.cover x).choose x)⁻¹ • v)=_
  have h := congrArg (fun g : G ↦ (c.flatGauge hc i x)⁻¹*g)
    (c.flatGauge_transition hc i (c.cover x).choose x hx (c.cover x).choose_spec)
  simp only [← mul_assoc,inv_mul_cancel,one_mul,mul_one] at h
  rw [← mul_smul,h]

def nativeFlatBasis {J : Type*} (b : Module.Basis J ℂ F) (x : X) :
    Module.Basis J ℂ (c.NativeFiber (F := F) hc x) :=
  b.map (c.nativeFlatEquiv hc x).symm.toLinearEquiv

end ANNS.CousinData.Cocycle

namespace ANNS.CousinData.Cocycle

variable {ι E X G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (c : Cocycle ι X G) (hc : c.IsFlat)

def nativeFlatSection (v : F) : ContMDiffSection 𝓘(ℝ,E) F ∞ (c.NativeFiber (F := F) hc) := by
  refine ⟨fun x ↦ (c.nativeFlatEquiv hc x).symm v,?_⟩
  intro x
  let i := (c.cover x).choose
  have hx : x ∈ c.U i := (c.cover x).choose_spec
  let e := (c.flatVectorCore (F := F) hc).localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i,rfl⟩⟩
  apply (e.contMDiffAt_section_iff hx).mpr
  have hs := FlatFrameSmoothness.contMDiffOn_of_locallyConstant_restrict (E := E)
    (f := fun y ↦ (c.flatGauge hc i y)⁻¹ • v) (c.isOpen_U i)
    ((c.flatGauge_locallyConstant hc i).comp (fun g : G ↦ g⁻¹ • v))
  apply (hs.contMDiffAt ((c.isOpen_U i).mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [(c.isOpen_U i).mem_nhds hx] with y hy
  rw [← congrFun (e.coe_linearMapAt_of_mem (R := ℂ) hy) ((c.nativeFlatEquiv hc y).symm v)]
  exact c.nativeFlatEquiv_coordinate hc i hy v

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem nativeFlatSection_apply (v : F) (x : X) :
    c.nativeFlatSection (E := E) hc v x=(c.nativeFlatEquiv hc x).symm v := rfl

end ANNS.CousinData.Cocycle
