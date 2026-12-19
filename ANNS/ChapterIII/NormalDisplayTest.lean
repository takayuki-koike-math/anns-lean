module

public import ANNS.ChapterIII.AdjointBidegrees
public import ANNS.ChapterIII.KahlerCoordinates

/-! # ANNS III.2.106. Testing equality of mixed bundle forms in a single normal display at each point -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open Complex NormalCoordinates

theorem local_zero (g : Fundamental.Metric b) {u : P.MixedForm U} (h : P.Metric)
    (hv : ∀ x ∈ U, ∃ (a : P.Inside U) (z : a.val.domain),
      a.val.e.symm z = x ∧ values u a z = 0) : u = 0 := by
  let α := h.pair (starE g P U u) u
  have hs (y : X) (hy : y ∈ U) : value g α y = 0 := by
    obtain ⟨a,z,rfl,he⟩ := hv y hy
    rw [value_chart g α a z.property]
    change localDensity g (h.pair (starE g P U u) u) a z = _
    rw [pair_quotient,pointPair,he,fiber_zero]
  apply Subtype.ext
  funext a i
  apply Bidegree.evaluate_ext
  intro z hz
  rw [show (0 : P.MixedForm U).val a i = 0 from rfl,map_zero]
  let Z : a.val.domain := ⟨z,hz⟩
  have ht := hs _ (a.property (a.val.from_domain hz))
  rw [value_chart g α a hz] at ht
  have hp : values u a Z = 0 := by
    by_contra hn
    exact (point_pos g h u a Z hn).ne' ((pair_quotient g h u u a Z).symm.trans ht)
  exact congrFun hp i

theorem normal_test (h : P.Metric) (hg : g.Kahler) {u v : P.MixedForm U}
    (he : ∀ (a : P.Inside U), (0 : H a.val.dim) ∈ a.val.domain →
      NormalAtZero (a.val.baseMetric g).m → ∀ i : Fin r,
      Bidegree.evaluate a.val.domain 0 (u.val a i) = Bidegree.evaluate a.val.domain 0 (v.val a i)) :
    u = v := by
  apply sub_eq_zero.mp
  apply local_zero g h
  intro y hy
  obtain ⟨c,hc,hs,h0,hn⟩ := g.normal_coordinates hg y
  obtain ⟨j,hj⟩ := P.cover y
  let a := P.display ⟨n,c⟩ hc (P.localFrame j)
  let d : P.Inside U := ⟨a.cut U,a.cut_in U⟩
  have ht : y ∈ d.val.base := ⟨⟨hs,hj⟩,hy⟩
  have hy0 : (0 : H d.val.dim) ∈ d.val.domain := by
    have hx := d.val.to_domain ht
    rwa [show d.val.e y = 0 from h0] at hx
  have hN : NormalAtZero (d.val.baseMetric g).m := by
    change NormalAtZero (baseEntries g c)
    rw [baseEntries_eq]
    exact formula_98.mp hn
  refine ⟨d,⟨0,hy0⟩,?_,?_⟩
  · change c.symm 0 = y
    rw [← h0,c.left_inv hs]
  · funext i
    exact (map_sub (Bidegree.evaluate d.val.domain 0) (u.val d i) (v.val d i)).trans
      (sub_eq_zero.mpr (he d hy0 hN i))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
