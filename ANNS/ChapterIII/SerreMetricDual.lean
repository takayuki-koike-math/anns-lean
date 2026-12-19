module

public import ANNS.ChapterIII.SerreLowerValues

/-! # ANNS III.2.121. Smooth conjugate metric dual in every bidegree, over arbitrary open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
variable (h : P.Metric)
variable (u : P.Form U p q)

theorem lower_smooth (a : P.Display) (i : Fin r)
    (z : H a.dim) (hz : z ∈ a.domain) (hu : a.e.symm z ∈ U) :
    ∃ (D : Opens (H a.dim)) (w : Local D), z ∈ D ∧
      ∀ᶠ y in 𝓝 z, lower h u a (a.e.symm y) i = Bidegree.evaluate D y w := by
  let d := a.cut U
  have hd : z ∈ d.domain := ⟨hz.1,a.from_domain hz,hu⟩
  refine ⟨d.domain,∑ j, scalar d.domain (h.gram d i j) *
    cbar d.domain (u.val ⟨d,a.cut_in U⟩ j),hd,?_⟩
  filter_upwards [d.domain.isOpen.mem_nhds hd] with y hy
  rw [lower,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  erw [wedge_eval,scalar_eval,smul_mul_assoc,one_mul,h.gram_apply d ⟨y,hy⟩,
    Form.point_column u a j hy,evaluate_bar]
  rfl

theorem dualValues_smooth : Q.SmoothValues U q p (B.dualValues h u) where
  degree c _ hc hu := lower_degree h u (B.flip.display c) hc hu
  transform c d _ hc hd hu := B.dualValues_change h u c d hc hd hu
  smooth c := lower_smooth h u (B.flip.display c)

def metricDual : Q.Form U q p := (B.dualValues_smooth h u).assemble.exists.choose

theorem metricDual_point (c : Q.Display) (hc : x ∈ c.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (B.metricDual h u) c x i = B.dualValues h u c x i :=
  (B.dualValues_smooth h u).assemble.exists.choose_spec c x hc hu i

theorem metricDual_frame (a : P.Display) (ha : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (B.metricDual h u) (B.display a) x i = lower h u a x i := by
  rw [B.metricDual_point h u _ ha hu,dualValues]
  let make (F : P.Frame a.T) : P.Display :=
    ⟨a.chart,a.admitted,a.T,F,a.base,a.source,a.valid⟩
  exact congrArg (fun F ↦ (show Bidegree.Alg a.dim from lower h u (make F) x i))
    (B.flip_frame a.frame)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
