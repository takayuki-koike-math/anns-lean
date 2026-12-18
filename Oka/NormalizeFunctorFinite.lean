module

public import Oka.NormalizeFunctorLaws

/-! Proper surjections and finite maps lift to proper surjections and finite maps. -/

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
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (a : Atlas A) (b : Atlas B) (u : Grauert.Map B A j) (d : Dense (normalPart A j))

theorem induced_onto (h : IsProperMap j) (t : Function.Surjective j) :
    Function.Surjective (induced a b u d) := by
  have i : main A ⊆ range (induced a b u d) := by
    intro z hz
    obtain ⟨y,e⟩ := t z.base
    obtain ⟨w,g⟩ := onto b y
    have s : (induced a b u d w).base = z.base :=
      (induced_base a b u d w).trans ((congrArg j g).trans e)
    exact ⟨w,(z.unique_regular s.symm hz).symm⟩
  have k : IsClosed (range (induced a b u d)) := by
    rw [← image_univ]
    exact (induced_proper a b u d h).isClosedMap _ isClosed_univ
  exact fun z => closure_minimal i k (main_dense a z)

theorem induced_fibre (h : ∀ x, (Fiber j x).Finite) (z : Branch A) :
    (Fiber (induced a b u d) z).Finite := by
  apply ((h z.base).biUnion (fun y _ => (finite_over b).finite y)).subset
  intro w hw
  refine mem_iUnion₂.mpr ⟨w.base,?_,rfl⟩
  exact (induced_base a b u d w).symm.trans (congrArg Branch.base
    (show induced a b u d w = z from hw))

theorem induced_finite (h : IsProperMap j) (t : ∀ x, (Fiber j x).Finite) :
    FiniteOver (induced a b u d) :=
  ⟨induced_fibre a b u d t,fun _ _ e => neighbourhood (induced_proper a b u d h) e⟩
end Oka.Grauert.Normalize
