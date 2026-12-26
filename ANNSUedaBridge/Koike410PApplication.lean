module

public import ANNSUedaBridge.Koike410PUedaRadius

/-! # ANNS V.4.10. Ueda's two estimates for the actual section and radius at infinity -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve
namespace Ruled

local notation "E₂" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable [T2Space X] [T2Space Y] [Nonempty Y]
    (b : A.Pure 1) (D : Presentation B J L)

variable {D} [CompactSpace X] [ConnectedSpace X]
    (g : Fundamental.Metric b) (hg : g.Kahler) (ht : LinearPart.Torsion L)
    (hn : ¬ D.HasSection) {r : Total D → ℝ}

include hg ht hn

/-- Theorem V.4.6 (i) with the radius used for V.4.10. -/
theorem ueda_growth (h : MetricRadius D r) {a : ℝ} (ha : 1 < a) :
    letI := surface b D
    let Z := range (infinity D)
    ∃ (V : Set (Total D)) (φ : Total D → ℝ) (c C : ℝ),
      IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧ 0 < c ∧ 0 < C ∧
      ∀ z ∈ V \ Z, c * r z ^ (-a) ≤ φ z ∧ φ z ≤ C * r z ^ (-a) := by
  let := surface b D
  let := manifold b D
  let := separated D
  exact theorem_4_6_i (smooth b D) (center_compact D) (center_connected D)
    (type_one b g hg ht hn) (ueda_radius b D h).radius (by simpa using ha)

/-- Theorem V.4.6 (ii), for subcritical growth on the punctured neighborhood. -/
theorem ueda_constancy (h : MetricRadius D r) {d : ℝ} (hd : 0 < d) (hl : d < 1)
    (u : Total D → ℝ) :
    letI := surface b D
    let Z := range (infinity D)
    PshGerm Z u → Tendsto (fun z => u z * r z ^ d) (punctured Z) (𝓝 0) →
      ∃ (V : Set (Total D)) (M : ℝ), IsOpen V ∧ Z ⊆ V ∧ ∀ z ∈ V \ Z, u z = M := by
  let := surface b D
  let := manifold b D
  let := separated D
  exact theorem_4_6_ii (smooth b D) (center_compact D) (center_connected D)
    (type_one b g hg ht hn) (ueda_radius b D h).radius hd (by simpa using hl)

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
