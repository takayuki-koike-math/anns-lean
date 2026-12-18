module

public import Oka.NormalizeModificationDense
public import Oka.NormalizeRiemann

/-! Bounded descent off the analytic failure locus for proper surjections. -/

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
variable {u : Grauert.Map B A j}

/-- Away from the obstruction locus one obtains a locally bounded function,
independently of the choices of inverse images on that locus. -/
theorem partial_descent (u : Grauert.Map B A j) (c : IsProperMap j)
    (e : Function.Surjective j) (t : ∀ y, j y = p → Hol B y r) :
    ∃ f, Off A (descentFailure u) p f ∧
      ∀ᶠ x in 𝓝 p, x ∉ descentFailure u → ∀ y, j y = x → f x = r y := by
  choose v hv using e
  let f := r ∘ v
  have near := closed_near c.isClosedMap fun y hy => (t y hy).near
  obtain ⟨C,hC,l⟩ := proper_bound c fun y hy => (t y hy).continuousAt
  have d : ∀ᶠ x in 𝓝 p, x ∉ descentFailure u →
      Hol A x f ∧ ∀ y, j y = x → f x = r y := by
    filter_upwards [near] with x h hx
    have s : DescendsAt u x := not_not.mp hx
    obtain ⟨g,hg,w⟩ := s r h
    have b : g =ᶠ[𝓝 x] f := w.mono fun z i => i _ (hv z)
    exact ⟨hg.congr b,fun y hy => b.self_of_nhds.symm.trans (w.self_of_nhds y hy)⟩
  refine ⟨f,⟨C,hC,?_⟩,d.mono fun _ i j => (i j).2⟩
  filter_upwards [l,d] with x k i j using ⟨(i j).1,k _ (hv x)⟩
end Oka.Grauert.Normalize
