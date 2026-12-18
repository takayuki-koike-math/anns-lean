module

public import Oka.CurveExceptional

/-! Analytic jumping loci and constancy in all degrees off the same discrete set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


include a h hf hM

/-- Every degree is stable off a single exceptional set. -/
theorem regular_point (hp : p ∉ exceptional c u M a) :
    ∀ q, numbers c u M q p = genericNumber c u M q p ∧
      FreeNear (Parameter.image u M q) p (numbers c u M q p) ∧ BijectiveAt c u M q a p := by
  intro i
  have he := (outside_iff c u M a h hf hM p).mp hp
  have h0 : numbers c u M i p = genericNumber c u M i p := by
    rw [jump_formula c u M i a h hf hM,he,he,add_zero,add_zero]
  exact ⟨h0,by rw [h0]; exact (minimum_iff c u M i a h hf hM p).mp h0⟩

theorem all_constant_iff (p : Y) :
    (∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, ∀ i, numbers c u M i y = numbers c u M i p) ↔
      p ∉ exceptional c u M a := by
  constructor
  · rintro ⟨V,hv,he⟩ ⟨i,hi⟩
    exact hi ((constant_iff c u M i a h hf hM p _).mp ⟨V,hv,fun y hy => he y hy i⟩).2
  intro hp
  obtain ⟨U,hu,hU⟩ := uniform_rank c u M a hf hM p
  let V : Opens Y := ⟨(exceptional c u M a)ᶜ,(exceptional_closed c u M a h hf hM).isOpen_compl⟩
  refine ⟨U ⊓ V,⟨hu,hp⟩,?_⟩
  intro y hy i
  rw [(regular_point c u M a h hf hM (p := y) hy.2 i).1,
    (regular_point c u M a h hf hM hp i).1,hU y hy.1 i]

theorem jump_analytic (n : ℕ) : AnalyticSubset B {p | n ≤ numbers c u M q p} := by
  rw [analytic_iff_equations]
  intro p
  obtain ⟨V,hv,r,hr,he⟩ := generic_comparison c u M q a h hf hM p
  by_cases hn : n ≤ numbers c u M q p
  · by_cases hnr : n ≤ r
    · refine ⟨V,hv,Fin 0,inferInstance,Fin.elim0,?_⟩
      intro x
      refine ⟨fun _ i => Fin.elim0 i,fun _ => ?_⟩
      by_cases hx : x.val = p
      · exact hx ▸ hn
      exact hnr.trans_eq (he _ x.property hx).1.symm
    apply (c.atlas.equations_point p).congr
    filter_upwards [V.isOpen.mem_nhds hv] with y hy
    change y = p ↔ n ≤ numbers c u M q y
    by_cases hne : y = p
    · subst y
      exact ⟨fun _ => hn,fun _ => rfl⟩
    rw [(he _ hy hne).1]
    exact iff_of_false hne hnr
  apply (EquationsAt.empty B p).congr
  filter_upwards [(jump_closed c u M q a h hf hM n).isOpen_compl.mem_nhds hn] with y hy
  exact iff_of_false id hy

end Oka.Grauert.Curve
