module

public import ANNS.ChapterIII.PicardLatticeBasis
public import ANNS.ChapterIII.UedaComponents

/-! # ANNS III.2.138. A full integral period lattice in H¹(X,ℝ) from the finite sampling cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [T2Space X] [CompactSpace X] (A : ComplexGeometry.Atlas X)

include A in
theorem countable_class (G : Type) [AddCommGroup G] [Countable G] :
    Countable (Class X G) := by
  obtain ⟨I,_,U,hu,_,rep⟩ := class_cover A
  let S := {z : (Fin 2 → I) → G // Closed (marks U z)}
  let f : S → Class X G := fun z => classOf hu _ z.property
  have hs : Surjective f := fun x => by
    obtain ⟨z,hz,he⟩ := rep G x
    exact ⟨⟨z,hz⟩,he⟩
  obtain ⟨_,h⟩ := hs.hasRightInverse
  exact Function.Injective.countable h.injective

variable (e : Class X ℝ ≃ₗ[ℝ] E)

def periodImage : AddSubgroup E :=
  (e.toAddEquiv.toAddMonoidHom.comp (onClass X integral)).range

omit [T2Space X] [CompactSpace X] in
theorem periodImage_iff (z : E) :
    z ∈ periodImage e ↔ onClass X turn (e.symm z) = 0 := by
  rw [Cech.kernel]
  exact exists_congr fun k => e.eq_symm_apply.symm

include A in
theorem periodImage_closed : IsClosed (periodImage e : Set E) := by
  obtain ⟨D,hD⟩ := exists_larger A e.toLinearMap
  let _ := unitaryMetric A e hD
  have hc := parameter_continuous A e hD 0
  have he : (periodImage e : Set E) = parameter e 0 ⁻¹' {0} := by
    ext z
    rw [Set.mem_preimage,Set.mem_singleton_iff,parameter,zero_add]
    exact periodImage_iff e z
  rw [he]
  exact isClosed_singleton.preimage hc

include A in
theorem periodImage_bounded :
    ∃ B : ℝ,∀ x : E,∃ y : E,x - y ∈ periodImage e ∧ ‖y‖ ≤ B := by
  obtain ⟨B,h⟩ := bounded_lifts A e.toLinearMap
  refine ⟨B,fun x => ?_⟩
  obtain ⟨y,hy,hb⟩ := h (e.symm x)
  refine ⟨e y,?_,hb⟩
  rw [periodImage_iff,map_sub,e.symm_apply_apply,map_sub,hy,sub_self]

include A in
theorem full_integral_lattice [FiniteDimensional ℝ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Submodule.span ℤ (Set.range b) = (periodImage e).toIntSubmodule := by
  let _ := countable_class A ℤ
  have hc : Countable (periodImage e) :=
    (Set.countable_range (fun x : Class X ℤ => e (onClass X integral x))).to_subtype
  obtain ⟨B,hb⟩ := periodImage_bounded A e
  exact lattice_basis (periodImage e) (periodImage_closed A e) B hb

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
