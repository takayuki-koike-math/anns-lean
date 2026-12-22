module

public import ANNSUedaBridge.DiscTheorem
public import ANNSUeda.ChapterV.CurveMetric

/-! # ANNS V.4.6. Consequences for singular Hermitian metrics on the curve line bundle. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV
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

open Surface
variable [T2Space X]

open DiscWeights

variable {a : ℝ} {r : X → ℝ}
    (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (hf : FiniteType Z m)

include hs hc hk hf

theorem bounded_tests (hr : Radius Z r) (ha : 0 < a) (hl : a < (m:ℝ)) :
    BoundedTests E Z (power r a) := by
  intro U u ho hz hp _ hg
  obtain ⟨V,M,hV,hsV,he⟩ := theorem_4_6_ii hs hc hk hf hr ha hl
    ⟨U,ho,hz,disc_weights_iff.mp hp⟩ ((hr.scale.slower_iff a).mp hg)
  exact ⟨M,eventually_punctured.mpr ⟨V,hV,hsV,fun x hx => (he x hx).le⟩⟩

/-- For every defining system, the canonical metric is minimal on the curve germ
and there are no finite semipositive weights on any neighborhood. -/
theorem finite_type_minimal (A : System Z J Ω) :
    (curveDivisor A (ANNS.ChapterIV.SmoothCurve.empty hs hc)).MinimalNear := by
  obtain ⟨r,hr⟩ := metric_radius_exists hs hc
  have hm : (0:ℝ) < m := by exact_mod_cast hf.1
  exact lemma_4_4_germ hc hk.nonempty (radius_adapted A _ hr.radius) (half_pos hm)
    (bounded_tests hs hc hk hf hr.radius (half_pos hm) (half_lt_self hm))

/-- In terms of the original equations and transition units of O(Z). -/
theorem finite_type_no_metric (A : System Z J Ω) {U : Set X} (ho : IsOpen U) (hz : Z ⊆ U)
    (φ : J → X → ℝ) (hp : ∀ i,Psh (A.domain i ∩ U) (φ i))
    (he : ∀ i j x,x ∈ (A.domain i ∩ A.domain j) ∩ U →
      φ i x = φ j x + logSq ((A.divisorLine (ANNS.ChapterIV.SmoothCurve.empty hs hc)).g i j x)) :
    False := by
  apply (finite_type_minimal hs hc hk hf A U ho hz).2
  refine ⟨φ,fun i => disc_weights_iff.mpr (hp i),?_⟩
  intro i j x hx
  exact (congrArg (fun z : ℝ => (z : WithBot ℝ))
    (he i j x ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩)).trans (WithBot.coe_add _ _)

end
end ANNS.ChapterV
