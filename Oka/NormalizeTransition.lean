module

public import Oka.NormalizeAtlas

/-! Analytic extensions of the coordinates of any other model. -/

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
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

/-- Composition with any scalar germ from the ambient space. -/
theorem Param.pull (m : Param A Z u v p) {F : V → ℂ} (h : AnalyticAt ℂ F (u p)) :
    Hol A p (F ∘ u) :=
  (m.represent _).mpr ⟨F,h,EventuallyEq.rfl⟩

/-- Scalar testing of holomorphic vector-valued germs. -/
def VectorHol (A : Functions X) (p : X) (u : X → V) : Prop :=
  ∀ l : V →L[ℂ] ℂ, Hol A p (l ∘ u)

theorem Param.coordinates (m : Param A Z u v p) : VectorHol A p u :=
  fun l => m.pull (l.analyticAt _)

theorem Param.vector [FiniteDimensional ℂ W] (m : Param A Z u v p)
    {w : X → W} (e : VectorHol A p w) :
    ∃ g : V → W, AnalyticAt ℂ g (u p) ∧ w =ᶠ[𝓝 p] g ∘ u := by
  let I := Fin (Module.finrank ℂ W)
  let b : W ≃L[ℂ] (I → ℂ) := (Module.finBasis ℂ W).equivFun.toContinuousLinearEquiv
  let l (i : I) : W →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp b.toContinuousLinearMap
  choose g hg he using fun i => (m.represent _).mp (e (l i))
  let G (z : V) (i : I) := g i z
  have hG : AnalyticAt ℂ G (u p) := AnalyticAt.pi hg
  refine ⟨b.symm ∘ G,(b.symm.analyticAt _).comp hG,?_⟩
  filter_upwards [eventually_all.mpr he] with y hy
  exact (b.symm_apply_apply (w y)).symm.trans
    (congrArg b.symm (show b (w y) = G (u y) from funext hy))

theorem Param.transition [FiniteDimensional ℂ W] {w : X → W} {r : W → X}
    (m : Param A Z u v p) (n : Param A T w r p) :
    ∃ g : V → W, AnalyticAt ℂ g (u p) ∧ w =ᶠ[𝓝 p] g ∘ u :=
  m.vector n.coordinates
end Oka.Grauert.Normalize
