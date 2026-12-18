module

public import Oka.NormalizeGenerators

/-! A single local analytic denominator for all intrinsic weak germs at nearby points. -/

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

/-- A denominator is nonvanishing on a dense open part locally and clears every
weak germ at each point of a neighborhood. -/
structure Clears (A : Functions X) (p : X) (d : X → ℂ) : Prop where
  hol : Hol A p d
  dense : p ∈ closure {x | d x ≠ 0}
  divide : ∀ f, Weak A p f → ∃ g, Hol A p g ∧ g =ᶠ[𝓝[reg A] p] d * f

variable [FiniteDimensional ℂ V] {d : V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem Model.dense_nonzero (m : Model A Z u v p)
    (t : Third.DenseAlong {z | z ∈ Z ∧ d z ≠ 0} Z (u p)) :
    p ∈ closure {x | (d ∘ u) x ≠ 0} := by
  rw [mem_closure_iff_frequently]
  intro e
  apply t.self_of_nhds m.atPoint.mem
  have s : ∀ᶠ z in 𝓝[Z] (u p), ¬d z ≠ 0 := by
    filter_upwards [m.atPoint.back.eventually e,m.atPoint.right] with z he hz h
    exact he (show d (u (v z)) ≠ 0 by rwa [hz])
  exact (eventually_nhdsWithin_iff.mp s).mono fun _ h h' => h h'.1 h'.2

theorem Model.denominator (m : Model A Z u v p) :
    ∃ d : V → ℂ, ∀ᶠ y in 𝓝 p, Clears A y (d ∘ u) := by
  obtain ⟨d,h⟩ := Third.common_denominator m.atPoint.analytic
  refine ⟨d,?_⟩
  filter_upwards [m.near,m.atPoint.cont.eventually h] with y n e
  obtain ⟨hd,hn,hf⟩ := e
  refine ⟨n.atPoint.pull hd,n.dense_nonzero (Third.dense_of_nz n.atPoint.analytic hd hn),
    fun f t => ?_⟩
  obtain ⟨g,hg,he⟩ := hf _ (n.weak_iff.mp t)
  refine ⟨g ∘ u,n.atPoint.pull hg,?_⟩
  filter_upwards [n.to_reg.eventually (eventually_nhdsWithin_iff.mpr he),
    n.inverse.filter_mono nhdsWithin_le_nhds] with z hz ei
  simp only [Function.comp_apply,id_eq] at ei hz
  exact (show g (u z) = d (u z) * f z by rwa [ei] at hz)

theorem denominator (a : Atlas A) (p : X) :
    ∃ d, ∀ᶠ y in 𝓝 p, Clears A y d := by
  obtain ⟨_,_,_,_,m⟩ := exists_model a p
  obtain ⟨_,h⟩ := m.denominator
  exact ⟨_,h⟩
end Oka.Grauert.Normalize
