module

public import ANNSUedaBridge.Koike410PSection

/-! # ANNS V.4.10. Density of the affine locus and regularity of the compactification -/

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

variable [T2Space X] [T2Space Y]

theorem section_limit {x : X} (h : x ∈ D.U i) :
    Tendsto (fun v : ℂ => embed D (D.put i (x,v⁻¹))) (𝓝[≠] (0 : ℂ))
      (𝓝 (infinity D x)) := by
  have g : ContinuousAt (fun v : ℂ => (x,v)) 0 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have r := (param_continuous (D := D) (i := i) (p := (x,0)) h).comp g
  have lim := r.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  rw [← param_zero D i x]
  apply Tendsto.congr' _ lim
  filter_upwards [self_mem_nhdsWithin] with v hv using param_ne D i x hv

theorem dense (D : Presentation B J L) : DenseRange (embed D) := by
  intro z
  rcases dichotomy D z with h | e
  · exact subset_closure h
  obtain ⟨i,h⟩ := D.covers (base D z)
  have a : infinity D (base D z) ∈ closure (range (embed D)) :=
    mem_closure_of_tendsto (section_limit h) (Eventually.of_forall fun _ => mem_range_self _)
  rwa [e] at a

omit [T2Space X] [T2Space Y] in
theorem infinity_closed (D : Presentation B J L) : IsClosed (range (infinity D)) := by
  rw [← complement]
  exact (open_embedding D).isOpen_range.isClosed_compl

theorem compactification [CompactSpace X] [Nonempty Y] (D : Presentation B J L) :
    CompactSpace (Total D) ∧ T2Space (Total D) ∧ Topology.IsOpenEmbedding (embed D) ∧
    DenseRange (embed D) ∧ (range (embed D))ᶜ = range (infinity D) ∧
    B.Regular (atlas D) (embed D) ∧ (atlas D).Regular A (base D) ∧
    A.Regular (atlas D) (infinity D) ∧ LeftInverse (base D) (infinity D) :=
  ⟨compact D,separated D,open_embedding D,dense D,complement D,affine_regular D,
    regular_base D,regular_infinity D,fun _ => rfl⟩

end Projective

end
end ANNS.ChapterV.Affine
