module

public import Oka.ConstructibleImage

/-! The ordinary closure of any set with compact Boolean descriptions is analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

theorem OnCompacts.inter (a : OnCompacts X S) (t : OnCompacts X T) :
    OnCompacts X (S ∩ T) := fun _ c => (a c).inter (t c)

theorem OnCompacts.union (a : OnCompacts X S) (t : OnCompacts X T) :
    OnCompacts X (S ∪ T) := fun _ c => (a c).union (t c)

theorem OnCompacts.compl (a : OnCompacts X S) : OnCompacts X Sᶜ :=
  fun _ c => (a c).compl

theorem OnCompacts.diff (a : OnCompacts X S) (t : OnCompacts X T) :
    OnCompacts X (S \ T) := a.inter t.compl

theorem analytic (a : AnalyticSubset X.A E) : OnCompacts X E :=
  fun K _ => (of_analytic a).on K

theorem closure_iff {x : X} (e : ∀ᶠ z in 𝓝 x, z ∈ E ↔ z ∈ S) :
    x ∈ closure E ↔ x ∈ closure S := by
  rw [mem_closure_iff_frequently,mem_closure_iff_frequently]
  exact ⟨fun a h => a ((h.and e).mono fun _ t u => t.1 (t.2.mp u)),
    fun a h => a ((h.and e).mono fun _ t u => t.1 (t.2.mpr u))⟩

theorem OnCompacts.closure (w : OnCompacts X S) : AnalyticSubset X.A (_root_.closure S) := by
  apply analytic_iff_equations.mpr
  intro x
  obtain ⟨K,c,k⟩ := exists_compact_mem_nhds x
  obtain ⟨A,t,e⟩ := w c
  apply (analytic_iff_equations.mp t.closure x).congr
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr k)] with z l
  exact closure_iff ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp l)).mono
    (fun y i => (e y i).symm))

theorem OnCompacts.closed (w : OnCompacts X S) (c : IsClosed S) : AnalyticSubset X.A S := by
  simpa only [c.closure_eq] using w.closure

theorem OnCompacts.image_closure (w : OnCompacts X S)
    (h : IsProperMap (fun x : (_root_.closure S : Set X) => f.base x.val)) :
    OnCompacts Y (f.base '' S) :=
  w.image w.closure h _root_.subset_closure
end Oka.Grauert.AnalyticSpace.Constructible
