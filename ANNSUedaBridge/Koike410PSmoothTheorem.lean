module

public import ANNSUedaBridge.Koike410PMetric

/-! # ANNS V.4.10. Compactification, smooth frame formula and growth estimates -/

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

/-- The complete geometric input for the divisor formulation. The two inferred
instances for the affine locus are supplied by the proof. -/
theorem theorem_4_10_smooth [ConnectedSpace X] [T2Space X] [CompactSpace X]
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection) :
    ∃ (_hne : Nonempty Y) (_ht₂ : T2Space Y),
      CompactSpace (Total D) ∧ T2Space (Total D) ∧ Topology.IsOpenEmbedding (embed D) ∧
      DenseRange (embed D) ∧ (range (embed D))ᶜ = range (infinity D) ∧
      B.Regular (atlas D) (embed D) ∧ (atlas D).Regular A (base D) ∧
      A.Regular (atlas D) (infinity D) ∧
      (∃ r, MetricRadius D r ∧ Continuous r ∧
        (atlas D).RealCOn ∞ (fun z => r z ^ 2) univ ∧ Conclusions D n r) ∧
      (∀ r, MetricRadius D r → Conclusions D n r) := by
  obtain ⟨t⟩ := D.reduce g hg ht
  obtain ⟨P⟩ := t.unit.gauge g hg
  let _ := t.unit.hausdorff
  let _ := has_finite D
  obtain ⟨hc,hs,ho,hd,he,ha,hp,hz,_⟩ := compactification D
  exact ⟨‹Nonempty Y›,‹T2Space Y›,hc,hs,ho,hd,he,ha,hp,hz,
    ⟨radius P,metric_radius P,continuous_radius P,smooth_square P,
      (metric_radius P).conclusions g hg ht hn⟩,fun _ m => m.conclusions g hg ht hn⟩

end Projective

end
end ANNS.ChapterV.Affine
