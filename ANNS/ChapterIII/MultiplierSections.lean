module

public import ANNS.ChapterIII.MultiplierAlgebra
public import ANNS.ChapterIII.IdealMembership

/-! # ANNS III.2.133. Ideals on all holomorphic section rings -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

open Atlas
variable {A : Atlas X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem extend_at (s : A.Ring U) {y : X} (hy : y ∈ U) :
    Atlas.extend s y = s.val ⟨y,hy⟩ := Atlas.extend_eq s ⟨y,hy⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem extend_continuous (s : A.Ring U) : ContinuousOn (Atlas.extend s) U :=
  fun _ hy ↦ (extend_good s hy).continuousAt.continuousWithinAt

def sections (A : Atlas X) (hφ : Admissible μ φ) (U : Opens X) : Ideal ↥(A.Ring U) where
  carrier := {s | ∀ x ∈ U, Near μ φ (Atlas.extend s) x}
  zero_mem' := by
    intro x hx
    apply near_zero.congr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact (extend_at (A := A) (0 : A.Ring U) hy).symm
  add_mem' := by
    intro s t hs ht x hx
    apply ((hs x hx).add (ht x hx) hφ hx (extend_continuous s)).congr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [Pi.add_apply,extend_at s hy,extend_at t hy,extend_at _ hy]
    rfl
  smul_mem' := by
    intro a s hs x hx
    apply ((hs x hx).mul (extend_good a hx).continuousAt).congr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [Pi.mul_apply,extend_at a hy,extend_at s hy,extend_at _ hy]
    rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem extend_res (i : V ⟶ U) (s : A.Ring U) (hx : x ∈ V) :
    Atlas.extend (A := A) (W := V) (A.object.space.presheaf.map i.op s) =ᶠ[𝓝 x] Atlas.extend s := by
  filter_upwards [V.isOpen.mem_nhds hx] with y hy
  rw [extend_at _ hy,extend_at s (i.le hy)]
  rfl

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
