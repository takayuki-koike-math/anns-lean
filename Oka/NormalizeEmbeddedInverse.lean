module

public import Oka.NormalizeEmbedded
public import Oka.NormalizeExplicitInverse

/-! A single ambient representative of a local right inverse suffices at a given point. -/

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
variable [FiniteDimensional ℂ V]

variable [FiniteDimensional ℂ W]

/-- A germ inverse need not be globally holomorphic on the ambient space. -/
theorem inverse_of_ambient {j : TopCat.of T ⟶ TopCat.of Z}
    (u : Grauert.Map (Stein.subspace T) (Stein.subspace Z) j)
    (a : ∀ z ∈ Z, AnalyticSetAt Z z) (b : ∀ t ∈ T, AnalyticSetAt T t)
    (x : Z) (t : Z → T) (k : j (t x) = x)
    (r : ∀ᶠ y in 𝓝 x, ∀ w, j w = y → t y = w) {l : V → W}
    (h : AnalyticAt ℂ l x.val) (e : ∀ᶠ y in 𝓝 x, (t y).val = l y.val) :
    HasInverseAt u x := by
  have c : ContinuousAt t x := by
    apply Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr
    exact (h.continuousAt.comp continuous_subtypeVal.continuousAt).congr (e.mono fun _ he => he.symm)
  refine ⟨t,k,r,?_⟩
  intro f hf
  obtain ⟨g,hg,i⟩ := (subspace_hol b _ f).mp hf
  refine (subspace_hol a x _).mpr ⟨g ∘ l,hg.comp_of_eq h e.self_of_nhds.symm,?_⟩
  filter_upwards [c.eventually i,e] with y hy he
  exact hy.trans (congrArg g he)
end Oka.Grauert.Normalize
