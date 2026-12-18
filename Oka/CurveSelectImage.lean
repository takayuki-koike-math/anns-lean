module

public import Oka.CurveSelectParam

/-! An analytic disc in any prescribed neighbourhood, with the entire punctured disc in the constructible set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

theorem NormalPoint.disc_map (h : NormalPoint X p) (v : E ∈ 𝓝 p) :
    ∃ j : disc ⟶ X, Function.Injective j.base ∧ j.base center = p ∧ range j.base ⊆ E := by
  obtain ⟨V,w,o,x⟩ := mem_nhds_iff.mp v
  obtain ⟨D,b,k,⟨c⟩⟩ := h.scalar (U := ⟨V,o⟩) x
  obtain ⟨g,i,e⟩ := chart_parameter (OpenPart.space D) c ⟨p,b⟩
  let t := OpenPart.inclusion D
  refine ⟨g ≫ t,?_,congrArg t.base e,?_⟩
  · exact (show Function.Injective t.base from Subtype.val_injective).comp i
  · rintro _ ⟨z,rfl⟩
    exact w (k ((g.base z : D).property))

theorem disc_selection_within (a : OnCompacts X S) (v : p ∈ closure S) (l : p ∉ S)
    (e : E ∈ 𝓝 p) :
    ∃ γ : disc ⟶ X, γ.base center = p ∧ range γ.base ⊆ E ∧
      ∀ z, z ≠ center → γ.base z ∈ S := by
  obtain ⟨Z,j,x,u,r,t⟩ := selection a v l
  have s : Tendsto j.base (𝓝 x) (𝓝 p) := r ▸ j.base.hom.continuous.tendsto x
  rw [eventually_nhdsWithin_iff] at t
  obtain ⟨g,i,m,n⟩ := u.disc_map (inter_mem (s e) t)
  refine ⟨g ≫ j,(congrArg j.base m).trans r,?_,fun z h => ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (n (mem_range_self z)).1
  exact (n (mem_range_self z)).2 fun b => h (i (b.trans m.symm))

theorem disc_selection (a : OnCompacts X S) (v : p ∈ closure S) (l : p ∉ S) :
    ∃ γ : disc ⟶ X, γ.base center = p ∧ ∀ z, z ≠ center → γ.base z ∈ S := by
  obtain ⟨γ,e,_,h⟩ := disc_selection_within a v l univ_mem
  exact ⟨γ,e,h⟩
end Oka.Grauert.AnalyticSpace.CurveSelection
