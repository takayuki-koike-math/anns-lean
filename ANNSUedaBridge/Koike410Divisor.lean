module

public import ANNSUedaBridge.Koike410Order
public import ANNSUedaBridge.Koike410Little

/-! # ANNS V.4.10. The three assertions in the divisor norm of the lecture notes -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y C : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L} {e : Y → C} {r : C → ℝ}
open Plurisubharmonic AnalyticGeometry

/-- ANNS V.4.10 (i)–(iii) for the compactification in the statement,
writing r for the norm of its canonical divisor section. The neighborhood
data consist of the chart v = 1/w and the local norm of its frame. -/
theorem theorem_4_10_divisor [ConnectedSpace X] [T2Space X] [CompactSpace X]
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection)
    [CompactSpace C] [T2Space C] (he : Topology.IsEmbedding e)
    (hc : InfinityCharts D e r) :
    (∃ f, D.Exhaustion f ∧ ReciprocalOrder e r f) ∧
    (∀ V : Set C, IsOpen V → (range e)ᶜ ⊆ V →
      ∀ u : Y → ℝ, B.PshOn (Plane.ofReal u) (e ⁻¹' V) → LittleOAtInfinity e r u →
        ∃ W : Set C, IsOpen W ∧ (range e)ᶜ ⊆ W ∧ W ⊆ V ∧
          ∃ a : ℝ, ∀ y, e y ∈ W → u y = a) ∧
    (n = 1 → (∃ f, D.Exhaustion f ∧ B.RealCOn ∞ f univ ∧
      B.StrictPshOn (Plane.ofReal f) univ ∧ ReciprocalOrder e r f) ∧
      SteinSpace B.object) ∧
    (2 ≤ n → ¬ ∃ f, B.StrictPshOn (Plane.ofReal f) univ) := by
  have h := theorem_4_10 g hg ht hn
  obtain ⟨f,hf⟩ := h.exhaustion
  refine ⟨⟨f,hf,hc.order he.continuous hf⟩,
    fun _ ho hz _ => hc.constant he h.rigid ho hz,?_,h.high⟩
  intro h₁
  obtain ⟨⟨F,hF,hs,hp⟩,hst⟩ := h.curve h₁
  exact ⟨⟨F,hF,hs,hp,hc.order he.continuous hF⟩,hst⟩

end
end ANNS.ChapterV.Affine
