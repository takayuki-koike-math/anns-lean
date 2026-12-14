module

public import ANNS.ChapterI.CylinderCorrection

/-! # I.8.46. Support control also for a noncompact base. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatCylinder

open Bundle CousinData BundleConnection.Primal FormHomotopy CompactCylinder
set_option synthInstance.maxHeartbeats 550000
set_option synthInstance.maxSize 65536
variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℝ × E)
local notation "Fib" => (Fin r → ℂ)
attribute [local instance] FlatMaps.charts FlatMaps.smooth
local notation "π₀" => (FlatMaps.projection ℝ M)
local notation "C₀" => (Cocycle.pullback c π₀)
local notation "c₀" => (Cocycle.pullback_isFlat c π₀ hc)

open scoped Distributions
open ExteriorDerivative
local notation "D₀" => (product c hc A)
local notation "U₀" => (Set.prod (Ioo (0:ℝ) 1) (univ : Set M))
local notation "S₀" => (supported c hc A univ)
local notation "S₁" => (supported C₀ c₀ D₀ U₀)
local notation "d₀" => (compactD c hc A univ)
local notation "d₁" => (compactD C₀ c₀ D₀ U₀)

open ParameterPrimitive
variable (θ : TestFunction interval ℝ ⊤) (hθ : (∫ s in (0:ℝ)..1,θ s)=1)
include hθ in
theorem corrected_supported (η : S₁ (p+1)) :
    correctedForm c hc A θ η ∈ S₁ p := by
  obtain ⟨K,hK,hU,hη⟩ := η.property
  have hs : tsupport θ ∪ Prod.fst '' K ⊆ Ioo (0:ℝ) 1 := by
    intro s h
    rcases h with h | ⟨w,hw,rfl⟩
    · exact θ.tsupport_subset h
    · exact (hU hw).1
  obtain ⟨a,b,ha,hb,hab⟩ := compact_interval_bounds
    (θ.hasCompactSupport.union (hK.image continuous_fst)) hs
  refine ⟨Icc a b ×ˢ (Prod.snd '' K),isCompact_Icc.prod (hK.image continuous_snd),
    fun z hz ↦ ⟨⟨ha.trans_le hz.1.1,hz.1.2.trans_lt hb⟩,mem_univ _⟩,?_⟩
  rintro ⟨t,x⟩ hn
  change (horizontalLift (E:=E) (F:=Fib) (p:=p)) (fiberIntegral c hc A η.val t x-
    (∫ s in (0:ℝ)..t,θ s) • fiberIntegral c hc A η.val 1 x)=0
  by_cases hx : x ∈ Prod.snd '' K
  · have ht : t ∉ Icc a b := fun h ↦ hn ⟨h,hx⟩
    let f := fun s ↦ timeContraction (rawCylinder c hc η.val.val (s,x))
    have hf : support f ⊆ Ioo a b := by
      intro s h
      apply hab
      right
      refine ⟨(s,x),?_,rfl⟩
      by_contra hz
      apply h
      unfold f
      rw [show rawCylinder c hc η.val.val (s,x)=0 from hη _ hz,map_zero]
    have hθs : support θ ⊆ Ioo a b := fun _ h ↦ hab (Or.inl (subset_tsupport θ h))
    change horizontalLift ((∫ s in (0:ℝ)..t,f s)-
      (∫ s in (0:ℝ)..t,θ s) • (∫ s in (0:ℝ)..1,f s))=0
    rcases not_and_or.mp ht with h | h
    · have ht' : t ≤ a := le_of_lt (lt_of_not_ge h)
      rw [integral_zero_below ha.le ht' hf,integral_zero_below ha.le ht' hθs,zero_smul,sub_zero,map_zero]
    · have ht' : b ≤ t := le_of_lt (lt_of_not_ge h)
      rw [integral_eq_unit_above ha.le hb.le ht' hf,integral_eq_unit_above ha.le hb.le ht' hθs,
        hθ,one_smul,sub_self,map_zero]
  rw [zero_off_projection c hc A η.val t hη hx,zero_off_projection c hc A η.val 1 hη hx]
  simp

def correction (η : S₁ (p+1)) : S₁ p :=
  ⟨correctedForm c hc A θ η,corrected_supported c hc A θ hθ η⟩

theorem correction_zero : correction c hc A θ hθ (0 : S₁ (p+1))=0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  change correctedFunction c hc A θ 0 z=0
  simp [correctedFunction,fiberIntegral,show rawCylinder (p:=p+1) c hc 0=0 from rfl]

end ANNS.FlatCylinder
