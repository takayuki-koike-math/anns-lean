module

public import Oka.NormalizeWeakModel

/-! Transfer Oka III to a uniform system of generators for weak germs on an abstract analytic space. -/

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

/-- A finite family generating all bounded holomorphic germs on the regular locus. -/
structure Frame (A : Functions X) (G : I → X → ℂ) (p : X) : Prop where
  weak : ∀ i, Weak A p (G i)
  span : ∀ f, Weak A p f → ∃ a : I → X → ℂ, (∀ i, Hol A p (a i)) ∧
    f =ᶠ[𝓝[reg A] p] fun x => ∑ i, a i x * G i x

def Uniform (A : Functions X) (G : I → X → ℂ) (p : X) : Prop :=
  ∀ᶠ x in 𝓝 p, Frame A G x

theorem Model.frame [FiniteDimensional ℂ V] (m : Model A Z u v p)
    {G : I → V → ℂ} (h : ∀ i, Third.WeakGerm (Third.smooth Z) (u p) (G i))
    (e : ∀ f, Third.WeakGerm (Third.smooth Z) (u p) f →
      Third.Combination (Third.smooth Z) (u p) G f) :
    Frame A (fun i => G i ∘ u) p := by
  refine ⟨fun i => m.weak_coord (h i),fun f hf => ?_⟩
  obtain ⟨a,ha,t⟩ := e _ (m.weak_iff.mp hf)
  refine ⟨fun i => a i ∘ u,fun i => m.atPoint.pull (ha i),?_⟩
  filter_upwards [m.to_reg.eventually (eventually_nhdsWithin_iff.mpr t),
    m.inverse.filter_mono nhdsWithin_le_nhds] with y hy he
  exact (congrArg f he.symm).trans hy

theorem Model.uniform [FiniteDimensional ℂ V] (m : Model A Z u v p) :
    ∃ (I : Type) (_ : Fintype I) (G : I → V → ℂ), Uniform A (fun i => G i ∘ u) p := by
  obtain ⟨I,t,G,hg,e⟩ := (Third.okaIII m.atPoint.analytic).1
  refine ⟨I,t,G,?_⟩
  filter_upwards [m.near,m.atPoint.cont.eventually e,
    m.atPoint.cont.eventually (eventually_all.mpr fun i => (hg i).near)] with y my ey hy
  exact my.frame hy ey

theorem uniform (a : Atlas A) (p : X) :
    ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Uniform A G p := by
  obtain ⟨_,_,_,_,m⟩ := exists_model a p
  obtain ⟨I,t,G,h⟩ := m.uniform
  exact ⟨I,t,_,h⟩
end Oka.Grauert.Normalize
