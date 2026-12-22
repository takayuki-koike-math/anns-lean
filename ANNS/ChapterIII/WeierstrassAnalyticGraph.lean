module

public import ANNS.ChapterIII.WeierstrassRule

/-! # Local sign rules for equality and graphs

An analytic formula on a set and the zero formula on its complement
give a graph rule even at the boundary. Only the formula along the
given parameter map is required to be analytic there.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Filter Topology
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem equal_rule {u v : E → V} {x : E} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    Rule x (fun y z => u y = v y ↔ u z = v z) := by
  let n := Module.finrank ℝ V
  let e : V ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let w (i : Fin n) (y : E) := e (u y - v y) i
  have hw (i : Fin n) : AnalyticAt ℝ (w i) x :=
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      ((e.analyticAt _).comp (hu.sub hv))
  have he (y : E) : u y = v y ↔ ∀ i, w i y = 0 := by
    constructor
    · intro h i
      simp [w,h]
    intro h
    apply sub_eq_zero.mp
    apply e.injective
    rw [map_zero]
    exact funext h
  refine ⟨Fin n,inferInstance,w,univ,hw,univ_mem,?_⟩
  intro y _ z _ h
  rw [he y,he z]
  exact forall_congr' fun i => (h i).zero

variable {X : Type} [TopologicalSpace X] {g : X → V} {q : E → X} {f : E → V} {x : E}

theorem graph_rule {A : Set X} (hq : ContinuousAt q x) (hf : AnalyticAt ℝ f x)
    (hA : Rule x (fun y z => q y ∈ A ↔ q z ∈ A)) (ho : ∀ t, t ∉ A → g t = 0)
    (hi : q x ∈ closure A → ∃ a : E → V, AnalyticAt ℝ a x ∧
      ∀ᶠ y in 𝓝 x, q y ∈ A → g (q y) = a y) :
    Rule x (fun y z => f y = g (q y) ↔ f z = g (q z)) := by
  have h₀ : Rule x (fun y z => f y = 0 ↔ f z = 0) :=
    equal_rule (v := fun _ => 0) hf analyticAt_const
  by_cases hx : q x ∈ closure A
  · obtain ⟨a,ha,he⟩ := hi hx
    refine (hA.and ((equal_rule hf ha).and h₀)).near he ?_
    intro y hy z hz h
    change q y ∈ A → g (q y) = a y at hy
    change q z ∈ A → g (q z) = a z at hz
    by_cases hm : q y ∈ A
    · rw [hy hm,hz (h.1.mp hm)]
      exact h.2.1
    rw [ho _ hm,ho _ (mt h.1.mpr hm)]
    exact h.2.2
  have hn : ∀ᶠ y in 𝓝 x, q y ∉ A := by
    filter_upwards [hq.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)] with y hy
    exact fun h => hy (subset_closure h)
  refine h₀.near hn ?_
  intro y hy z hz h
  rw [ho (q y) hy,ho (q z) hz]
  exact h

end ANNS.ChapterIII.Triangulations.WeierstrassLift
