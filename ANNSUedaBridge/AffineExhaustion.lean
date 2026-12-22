module

public import ANNSUedaBridge.AffineScale

/-! # ANNS V.4.10. Exhaustion of exact reciprocal order. -/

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
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Plurisubharmonic

/-- Growth in the fiberwise compactification. On one finite family of
relatively compact charts, the local defining functions vᵢ = 1/wᵢ of infinity
work with *common* constants. -/
def FirstOrder (D : Bundle A B J) (f : Y → ℝ) : Prop :=
  ∃ S : Panels D, ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 < C ∧
    ∀ i : S.Index, ∀ y : Y, D.π y ∈ S.patch i →
      let w := D.w (S.tag i) y
      R ≤ f y ∨ R ≤ ‖w‖ →
        w ≠ 0 ∧ ‖w⁻¹‖⁻¹ / C ≤ f y ∧ f y ≤ C * ‖w⁻¹‖⁻¹

structure Exhausts (D : Bundle A B J) (f : Y → ℝ) : Prop where
  continuous : Continuous f
  psh : B.PshOn (Plane.ofReal f) univ
  proper : ∀ r : ℝ, IsCompact {y | f y ≤ r}
  smooth : ∃ K : Set Y, IsCompact K ∧ B.RealCOn ∞ f Kᶜ
  scale : FirstOrder D f

variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

theorem exhausts [T2Space X] [CompactSpace X] : Exhausts D p.ψ := by
  obtain ⟨S⟩ := D.panels
  obtain ⟨C,hC,ht⟩ := p.scale S
  refine ⟨p.continuous,p.psh,p.compact,⟨_,?_,p.smooth⟩,
    S,2*C,by positivity,2,by norm_num,fun i y hy => (ht i y hy).2⟩
  rw [← p.graph]
  exact p.compact_level 0

end Gauge

/-- ANNS V.4.10(i) in unitary flat frames. No nonvanishing assumption
on the translation class is needed for this part. -/
theorem theorem_4_10_i [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (D : Bundle A B J) :
    ∃ ψ : Y → ℝ, Exhausts D ψ :=
  (D.gauge g hg).elim fun p => ⟨_,p.exhausts⟩

end
end ANNS.ChapterV.Affine
