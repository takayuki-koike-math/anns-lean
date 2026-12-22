module

public import ANNS.ChapterIII.IntrinsicFunctions
public import ANNS.ChapterIII.HolomorphicPrinciples

/-! # ANNS III.2.149. Continuation of the equality of two holomorphic germs on a manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Concavity

open ComplexGeometry ComplexTangent Set Metric Filter
open scoped ContDiff Topology ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {a : ComplexGeometry.Chart X} {U W : Opens X} {x : X} {f : X → ℂ}

theorem identity_near {g : X → ℂ} (b : A.Good f x) (c : A.Good g x)
    (j : x ∈ closure (interior {y | f y = g y})) : f =ᶠ[𝓝 x] g := by
  let a := A.chart x
  have e : x ∈ a.e.source := A.mem x
  have h : AnalyticAt ℂ (f ∘ a.e.symm) (a.e x) := b
  have l : AnalyticAt ℂ (g ∘ a.e.symm) (a.e x) := c
  obtain ⟨r,p,t⟩ := Metric.mem_nhds_iff.mp
    (h.eventually_analyticAt.and l.eventually_analyticAt)
  have i := (a.e.continuousAt e).eventually (ball_mem_nhds (a.e x) p)
  obtain ⟨y,jy,u,w⟩ :=
    ((mem_closure_iff_frequently.mp j).and_eventually (i.and (a.e.open_source.mem_nhds e))).exists
  have q : f =ᶠ[𝓝 y] g := mem_interior_iff_mem_nhds.mp jy
  have hf : AnalyticOnNhd ℂ (f ∘ a.e.symm) (ball (a.e x) r) :=
    fun _ hz => (t hz).1
  have hg : AnalyticOnNhd ℂ (g ∘ a.e.symm) (ball (a.e x) r) :=
    fun _ hz => (t hz).2
  have d := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_ball _ _).isPreconnected u (q.comp_tendsto (a.e.tendsto_symm w))
  filter_upwards [i,a.e.eventually_left_inverse e] with z hz ez
  simpa only [Function.comp_apply,ez] using d hz

theorem identity {g : X → ℂ} (h : ∀ y ∈ W, A.Good f y) (k : ∀ y ∈ W, A.Good g y)
    (t : IsPreconnected (W : Set X)) (w : x ∈ W) (e : f =ᶠ[𝓝 x] g) :
    EqOn f g W := by
  have d : (W : Set X) ⊆ interior {y | f y = g y} := by
    refine t.subset_of_closure_inter_subset isOpen_interior
      ⟨x,w,mem_interior_iff_mem_nhds.mpr e⟩ ?_
    rintro y ⟨j,l⟩
    exact mem_interior_iff_mem_nhds.mpr (identity_near (h y l) (k y l) j)
  exact fun _ i => interior_subset (d i)

theorem peak_near (b : A.Good f x) (m : IsLocalMax (norm ∘ f) x) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  let a := A.chart x
  have e : x ∈ a.e.source := A.mem x
  have h : AnalyticAt ℂ (f ∘ a.e.symm) (a.e x) := b
  have j : IsLocalMax (norm ∘ (f ∘ a.e.symm)) (a.e x) := by
    filter_upwards [(a.e.tendsto_symm e).eventually m] with z hz
    simpa only [Function.comp_apply,a.e.left_inv e] using hz
  have d := Complex.eventually_eq_of_isLocalMax_norm
    (h.eventually_analyticAt.mono (fun _ l => l.differentiableAt)) j
  filter_upwards [(a.e.continuousAt e).eventually d,a.e.eventually_left_inverse e] with y hy ey
  simpa only [Function.comp_apply,ey,a.e.left_inv e] using hy

theorem peak (h : ∀ y ∈ W, A.Good f y) (t : IsPreconnected (W : Set X))
    (w : x ∈ W) (m : IsLocalMax (norm ∘ f) x) :
    EqOn f (fun _ => f x) W :=
  identity h (fun _ _ => analyticAt_const) t w (peak_near (h x w) m)

end ANNS.ChapterIII.Cartan.Boundary.Concavity
