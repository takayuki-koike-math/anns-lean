module

public import ANNSUedaBridge.Koike410PApplication

/-! # ANNS V.4.10. The original affine data give both theorems with a common divisor radius -/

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

omit [T2Space Y] [Nonempty Y] in
/-- For a compact Kähler curve, V.4.10 and both parts of V.4.6 on the same
completion. The radius and the finite type are outputs. -/
theorem affine_and_ueda [ConnectedSpace X] [CompactSpace X]
    (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection) :
    ∃ (_hne : Nonempty Y) (_ht₂ : T2Space Y),
      letI := surface b D
      letI := manifold b D
      let Z := range (infinity D)
      FiniteType Z 1 ∧ Smooth Z ∧
      ∃ r : Total D → ℝ, MetricRadius D r ∧ ANNS.ChapterV.MetricRadius Z r ∧
        Conclusions D 1 r ∧
        (∀ a : ℝ, 1 < a →
          ∃ (V : Set (Total D)) (φ : Total D → ℝ) (c C : ℝ),
            IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧ 0 < c ∧ 0 < C ∧
            ∀ z ∈ V \ Z, c * r z ^ (-a) ≤ φ z ∧ φ z ≤ C * r z ^ (-a)) ∧
        ∀ d : ℝ, 0 < d → d < 1 → ∀ u : Total D → ℝ, PshGerm Z u →
          Tendsto (fun z => u z * r z ^ d) (punctured Z) (𝓝 0) →
           ∃ (W : Set (Total D)) (M : ℝ), IsOpen W ∧ Z ⊆ W ∧ ∀ z ∈ W \ Z, u z = M := by
  obtain ⟨t⟩ := D.reduce g hg ht
  obtain ⟨P⟩ := t.unit.gauge g hg
  let := t.unit.hausdorff
  let := has_finite D
  let := surface b D
  let := manifold b D
  have m := metric_radius P
  exact ⟨‹Nonempty Y›,‹T2Space Y›,finite_of_reduction b t hn,smooth b D,radius P,m,
    ueda_radius b D m,m.conclusions g hg ht hn,
    fun _ ha => ueda_growth b g hg ht hn m ha,
    fun _ hd hl u => ueda_constancy b g hg ht hn m hd hl u⟩

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
