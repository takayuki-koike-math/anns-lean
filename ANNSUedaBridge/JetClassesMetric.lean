module

public import ANNSUedaBridge.JetClassesSmooth
public import ANNSUedaBridge.SemipositiveArithmetic

/-! # ANNS V.3.4 and its formal comparison for compact smooth curves in surfaces. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
open ANNS.ChapterIV.SmoothCurve
local notation "E₂" => ℂ × ℂ
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {Ω : Set X} {A : System Z J Ω} {m : ℕ}
    {D₂ : Divisor E₂ Z J}

variable [T2Space X]

namespace Curve
variable (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (ha : A.Order 1)
include hk ha

/-- On a surface one may use finite-valued psh weights in the formal conclusion.
This follows from the slow-growth theorem for finite type. -/
theorem formal_of_finite_weights (hw : (divisor hs hc A).HasFinite) :
    (A.ueda (ANNS.ChapterIV.SmoothCurve.empty hs hc)).formalClass A.covers = 1 :=
  (System.formal_iff_infinite (ANNS.ChapterIV.SmoothCurve.empty hs hc) hs hc ha).mpr
    (infinite_of_finite_weights hs hc hk ha hw)

/-- Theorem V.3.4 and the paragraph following it, in dimension two.
The fixed trivialization on the reduced curve can be prescribed. -/
theorem theorem_3_4 (hw : (divisor hs hc A).HasSmooth) :
    InfiniteType Z ∧
    (A.ueda (ANNS.ChapterIV.SmoothCurve.empty hs hc)).formalClass A.covers = 1 ∧
    (∃ s : (A.ueda (ANNS.ChapterIV.SmoothCurve.empty hs hc)).CompatibleSections Z,
      s.jet 0 = System.centerFrame (ANNS.ChapterIV.SmoothCurve.empty hs hc) ha ∧ ∀ n,(s.jet n).Generates) ∧
    (Line.FPLB Z → (A.ueda (ANNS.ChapterIV.SmoothCurve.empty hs hc)).TrivialNear Z) := by
  have hi := infinite_of_finite_weights hs hc hk ha hw.finite
  have hf := formal_of_finite_weights hs hc hk ha hw.finite
  exact ⟨hi,hf,(System.lifts_center_iff (hs.reduced hc.isClosed) hc (ANNS.ChapterIV.SmoothCurve.empty hs hc) ha).mp
    ((System.infinite_iff hs hc ha).mpr hi),fun hp => hp _ _ hf⟩

theorem comparison_of_fplb (hf : Line.FPLB Z) :
    (divisor hs hc A).HasFinite ↔ (A.ueda (ANNS.ChapterIV.SmoothCurve.empty hs hc)).TrivialNear Z :=
  ⟨fun hw => hf _ _ (formal_of_finite_weights hs hc hk ha hw),
    fun hp => (flat_of_frame _ hp).smooth.finite⟩

theorem semipositive_of_fplb (hf : Line.FPLB Z) :
    (divisor hs hc A).Semipositive hc.isClosed ↔ InfiniteType Z := by
  rw [Divisor.global_iff hc]
  exact ⟨fun hw => infinite_of_finite_weights hs hc hk ha hw.finite,
    fun hi => (flat_of_frame _
      ((System.infinite_iff_beta_of_fplb (ANNS.ChapterIV.SmoothCurve.empty hs hc) hs hc ha hf).mp hi)).smooth⟩

end Curve
end
end ANNS.ChapterV.DiscWeights
