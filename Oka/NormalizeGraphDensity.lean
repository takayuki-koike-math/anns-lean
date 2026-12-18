module

public import Oka.NormalizeGraphLift

/-! Dense nonexceptional points approximate every branch in the embedded image. -/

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
variable {p x : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x)
variable {d : V → ℂ} {F : I → V → ℂ} (y : pre (projection A) U)
variable (e : Equations A u G d F y.val.base)

include h t in
theorem branch_in_graph (a : Atlas A) (hw : w.base ∈ U)
    (r : ∀ᶠ x in 𝓝 w.base, x ∈ closure {y | d (u y) ≠ 0} ∧
      ∀ z : Branch A, z.base = x → ∀ i, F i (u x) = d (u x) * z.val (G i)) :
    coordinates u G w ∈ closure (rationalGraph Z d F) := by
  have hd := dense_pull (w := w) a (r.mono fun _ e => e.1)
  have i := (coordinates_cont (w := w) (h ⟨_,hw⟩) (t ⟨_,hw⟩)).tendsto
  apply mem_closure_iff_frequently.mpr
  apply i.frequently
  have j := (continuous_base A).tendsto w
  apply ((mem_closure_iff_frequently.mp hd).and_eventually
    (j.eventually ((U.isOpen.eventually_mem hw).and r))).mono
  exact fun z hz => ⟨⟨(h ⟨_,hz.2.1⟩).mem,hz.2.2.2 z rfl⟩,hz.1⟩

variable [T2Space X] [LocallyCompactSpace X]

include h t y e in
theorem range_near_graph (a : Atlas A) :
    ∀ᶠ z in 𝓝 (chartMap A U u G y), z ∈ range (chartMap A U u G) →
      z ∈ closure (rationalGraph Z d F) := by
  apply image_near (chart_embedding h t)
  have i : Tendsto (fun z : pre (projection A) U => z.val.base) (𝓝 y) (𝓝 y.val.base) :=
    ((continuous_base A).comp continuous_subtypeVal).tendsto _
  filter_upwards [i.eventually e.2.2.eventually_nhds] with z hz
  exact branch_in_graph h t (w := z.val) a z.property hz
end Oka.Grauert.Normalize
