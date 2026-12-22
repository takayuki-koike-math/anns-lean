module

public import ANNSUedaBridge.FormalIVGermInduction
public import ANNS.ChapterIII.SmoothAnalyticGerm
public import ANNS.ChapterIII.ComplexSecondCoherence
public import ANNS.ChapterIII.AnalyticGermClosure

/-! # ANNS IV.2.14. The vanishing test for locally represented classes -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open Branches
variable {A B : Set R.space} {f : Family R}

abbrev equationsOf (R : LocRingSpC) (A : Set R.space) : Ideals R :=
  (vanishing R A).atPoint

theorem finite_equations (h : IsComplexSpace R) (a : AnalyticSubset R A) (x : R.space) :
    FiniteNear (equationsOf R A) x := by
  obtain ⟨V,v,m,s,_,t⟩ := common_generators h a x
  refine ⟨m,ofSection ∘ s,fun i => ofSection_regular _ v,?_⟩
  filter_upwards [V.isOpen.mem_nhds v] with y hy
  refine (t y hy).trans (congrArg Ideal.span (congrArg Set.range (funext fun i => ?_)))
  exact (ofSection_apply (s i) hy).symm

theorem section_test (s : Ringed.Sections R.space U) (u : x ∈ U) :
    germAt R u s ∈ equationsOf R A x ↔
      setGerm R x A ≤ setGerm R x (ZeroSet (R := R) (fun _ : Fin 1 => s)) := by
  rw [equationsOf,vanishing_germ u s,set_le]
  constructor
  · intro e
    filter_upwards [e,U.isOpen.mem_nhds u] with y hy v
    exact fun k => (zeros_iff _ v).mpr (fun _ => hy v k)
  · intro e
    filter_upwards [e] with y hy
    exact fun v k => (zeros_iff _ v).mp (hy k) 0

/-- One zero set tests ideal membership at every point of a neighbourhood
where the class has a single representative. -/
theorem Modulo.test (e : Modulo (equationsOf R A) f x) :
    ∃ B : Set R.space, Analytic R x (setGerm R x B) ∧
      ∀ᶠ y in 𝓝 x, f y ∈ equationsOf R A y ↔ setGerm R y A ≤ setGerm R y B := by
  obtain ⟨g,⟨U,u,s,b⟩,d⟩ := e
  refine ⟨_,⟨U,u,1,fun _ => s,rfl⟩,?_⟩
  filter_upwards [d,U.isOpen.mem_nhds u] with y hy v
  rw [← section_test s v,← b y v]
  constructor
  · intro k
    simpa only [sub_sub_cancel] using (equationsOf R A y).sub_mem k hy
  · intro k
    simpa only [sub_add_cancel] using (equationsOf R A y).add_mem hy k

end Frisch

end ANNS.ChapterIV.SteinLimit
