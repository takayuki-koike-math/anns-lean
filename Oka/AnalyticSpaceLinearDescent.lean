module

public import Oka.AnalyticSpaceLinearAssemble

/-! The functor of linear forms is a sheaf for analytic open covers, without any finiteness hypothesis on the module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension


namespace LinearSpace
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I : Type} {C : I → AnalyticSpace} {u : ∀ i, C i ⟶ T}
variable (a : ∀ i, OpenImmersion (u i)) (d : ∀ x : T, ∃ i, x ∈ Set.range (u i).base)

include a d in
theorem separated {v w : Form M T} (h : ∀ i, v.reindex (u i) = w.reindex (u i)) :
    v = w := by
  have p : v.over = w.over := OpenFamily.hom_ext a d fun i => congrArg Form.over (h i)
  obtain ⟨m,rfl⟩ := Form.over_eq _ w p
  refine Form.ext rfl fun U s _ => Eq.trans ?_ (ρ_id _).symm
  exact OpenFamily.section_ext a d fun i => (Form.value_eq (h i) s le_rfl).trans (ρ_id _)

theorem descent (M : SheafOfModules.{0} Y.R) : (problem M).Descent := by
  intro T I C u a d v h
  obtain ⟨g,t,_⟩ := OpenFamily.glue a d (fun i => (v i).over)
    (fun i j _ f k e => congrArg Form.over (h i j f k e))
  choose w r using fun i => Form.over_eq _ (v i) (t i)
  obtain ⟨m,b⟩ := assemble a d g w (by
    intro i j S f k e
    rw [r,r]
    exact h i j f k e)
  refine ⟨Form.mk g m,fun i => (b i).trans (r i),?_⟩
  exact fun _ e => separated a d fun i => (e i).trans ((b i).trans (r i)).symm
end LinearSpace
end Oka.Grauert.AnalyticSpace
