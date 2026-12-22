module

public import ANNSUedaBridge.Transition
public import ANNSUeda.ChapterV.ChartSigns

/-! # ANNS V.4.6. A smooth positive coefficient gives the intrinsic growth estimate. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

variable {φ : X → ℝ} {a : ℝ}

/-- The coefficient is smooth across the entire center, and is normalized
on that center. This is stronger than comparison up to positive constants. -/
def SmoothFactor (Z : Set X) (a : ℝ) (φ : X → ℝ) : Prop :=
  ∀ z : Z,∃ (D : Equation Z z) (b : X → ℝ),∀ᶠ x in 𝓝 z.val,
    SmoothAt b x ∧ 0 < b x ∧ (x ∈ Z → b x = 1) ∧
    (x ∉ Z → φ x = ‖D.func x‖ ^ (-a) * b x)

theorem SmoothFactor.normalized (h : SmoothFactor Z (2*m) φ) : NormalizedAt Z m φ := h

theorem SmoothFactor.transverse (h : SmoothFactor Z a φ) (ha : 0 ≤ a) : Transverse Z a φ := by
  apply transverse_of_bounds ha
  intro z
  obtain ⟨D,b,hb⟩ := h z
  have ht : Tendsto b (𝓝 z.val) (𝓝 1) := by
    rw [← hb.self_of_nhds.2.2.1 z.property]
    exact hb.self_of_nhds.1.continuousAt
  refine ⟨D,1/2,2,by norm_num,by norm_num,eventually_inf_principal.mpr ?_⟩
  filter_upwards [hb,ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with y hy hl hu hn
  rw [hy.2.2.2 hn,mul_comm _ (b y)]
  exact ⟨mul_le_mul_of_nonneg_right hl.le (Real.rpow_nonneg (norm_nonneg _) _),
    mul_le_mul_of_nonneg_right hu.le (Real.rpow_nonneg (norm_nonneg _) _)⟩

namespace Family

variable (F : Family A)

theorem at_chart {i : Z} (hx : x ∈ (F.box i).e.source) :
    Coordinates.At (F.box i).e x :=
  Coordinates.of_open hx (F.box i).hol.fwd (F.box i).hol.inv

theorem zero_iff {i : Z} (hx : x ∈ (F.box i).e.source) :
    ((F.box i).e x).2 = 0 ↔ x ∈ Z := by
  change ((fun x => ((F.box i).e x).2) x) = 0 ↔ _
  rw [(F.box i).eqn hx]
  exact A.zero_iff _ _ ((F.box i).sub hx)

theorem equation_near {i : Z} (h : z ∈ F.U i) :
    let D := ANNS.ChapterV.equation A.toCover (F.box i).index z (F.domain h)
    ∀ᶠ x in 𝓝 z.val, D.func x = ((F.box i).e x).2 := by
  filter_upwards [(F.box i).e.open_source.mem_nhds (F.within h)] with x hx
  exact ((F.box i).eqn hx).symm

end Family

end
end ANNS.ChapterV.Surface
