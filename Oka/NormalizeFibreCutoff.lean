module

public import Oka.NormalizeOtherDescent

/-! Realize one function germ and zero on the other branches of a finite normalization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j} (h : IsNormalization u)

include h

/-- Extend any one germ along the fibre by zero germs at all the other points. -/
theorem IsNormalization.isolate [T2Space Y] (k : Hol B q r) :
    ∃ s : Y → ℂ, r =ᶠ[𝓝 q] s ∧ (∀ y, j y = j q → Hol B y s) ∧
      ∀ y, j y = j q → y ≠ q → s y = 0 := by
  obtain ⟨D,o,e⟩ := (h.finite.finite (j q)).t2_separation
  let i : Fiber j (j q) := ⟨q,rfl⟩
  let s (y : Y) := if y ∈ D i then r y else 0
  have t : r =ᶠ[𝓝 q] s :=
    ((o i).2.eventually_mem (o i).1).mono fun _ hy => (ite_eq_left hy).symm
  have a (y : Y) (hy : j y = j q) (hn : y ≠ q) : s =ᶠ[𝓝 y] 0 := by
    let z : Fiber j (j q) := ⟨y,hy⟩
    filter_upwards [(o z).2.eventually_mem (o z).1] with x hx
    exact ite_eq_right fun h => hn (e.elim_set z.property i.property x hx h)
  refine ⟨s,t,?_,fun y hy hn => (a y hy hn).self_of_nhds⟩
  intro y hy
  by_cases l : y = q
  · subst y; exact k.congr t
  exact hol_zero.congr (a y hy l).symm
end Oka.Grauert.Normalize
