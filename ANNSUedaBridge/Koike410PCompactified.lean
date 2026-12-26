module

public import ANNSUedaBridge.Koike410PContinuity
public import ANNSUedaBridge.Koike410PDense

/-! # ANNS V.4.10. The compactified form of the affine line bundle theorem without additional chart data -/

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

/-- The two estimates in terms of a divisor radius and the dimension dichotomy. -/
def Conclusions (D : Presentation B J L) (n : ℕ) (r : Total D → ℝ) : Prop :=
  (∃ f, D.Exhaustion f ∧ ReciprocalOrder (embed D) r f) ∧
  (∀ V : Set (Total D), IsOpen V → range (infinity D) ⊆ V →
    ∀ u : Y → ℝ, B.PshOn (Plane.ofReal u) (embed D ⁻¹' V) → LittleOAtInfinity (embed D) r u →
      ∃ W : Set (Total D), IsOpen W ∧ range (infinity D) ⊆ W ∧ W ⊆ V ∧
        ∃ a : ℝ, ∀ y, embed D y ∈ W → u y = a) ∧
  (n = 1 → (∃ f, D.Exhaustion f ∧ B.RealCOn ∞ f univ ∧
    B.StrictPshOn (Plane.ofReal f) univ ∧ ReciprocalOrder (embed D) r f) ∧
    SteinSpace B.object) ∧
  (2 ≤ n → ¬ ∃ f, B.StrictPshOn (Plane.ofReal f) univ)

variable [ConnectedSpace X] [T2Space X] [CompactSpace X]
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection)
include g hg ht hn

theorem of_charts {r : Total D → ℝ} (h : InfinityCharts D (embed D) r) :
    Conclusions D n r := by
  obtain ⟨t⟩ := D.reduce g hg ht
  let _ := t.unit.hausdorff
  let _ := compact D
  let _ := separated D
  unfold Conclusions
  rw [← complement D]
  exact theorem_4_10_divisor g hg ht hn (embedding D) h

/-- The projective completion, radius, and conclusions use only the original
affine presentation, Kähler metric, torsion condition and absence of a section. -/
theorem theorem_4_10_compactified :
    CompactSpace (Total D) ∧ T2Space (Total D) ∧ Topology.IsOpenEmbedding (embed D) ∧
    DenseRange (embed D) ∧ (range (embed D))ᶜ = range (infinity D) ∧
    ∃ r : Total D → ℝ, Continuous r ∧
      (∀ z, r z = 0 ↔ z ∈ range (infinity D)) ∧ (∀ y, 0 < r (embed D y)) ∧
      InfinityCharts D (embed D) r ∧ Conclusions D n r := by
  obtain ⟨t⟩ := D.reduce g hg ht
  obtain ⟨P⟩ := t.unit.gauge g hg
  let _ := t.unit.hausdorff
  have h := infinity_charts P
  exact ⟨compact D,separated D,open_embedding D,dense D,complement D,
    radius P,continuous_radius P,radius_zero P,radius_positive P,h,of_charts g hg ht hn h⟩

end Projective

end
end ANNS.ChapterV.Affine
