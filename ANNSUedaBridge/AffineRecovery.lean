module

public import ANNSUedaBridge.AffineFrame

/-! # ANNS V.4.10. Recovery of adapted coordinates and isolation of a holomorphic fiber. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y}
namespace Gauge
namespace Frame
variable (S : Frame p x)

theorem packed (hy : D.π y ∈ S.V) :
    S.restore (pack (S.Z ∘ D.π) S.W y) = y := by
  change D.put S.P.i (S.back (S.Z (D.π y))) (S.W y - S.c (S.back (S.Z (D.π y)))) = _
  rw [S.undo _ hy, W, add_sub_cancel_right, D.recover (S.here hy)]

theorem restore_good (hy : D.π y ∈ S.V) :
    (plain 2).RegularAt B S.restore (pack (S.Z ∘ D.π) S.W y) := by
  let z := pack (S.Z ∘ D.π) S.W y
  let b := fun u : H 2 => S.back (u 0)
  have h : (plain 2).RegularAt A b z :=
    (S.inv _ hy).comp (F := fun u : H 2 => u 0) (line_iff.mpr (projection_good _ z))
  have hm : b z ∈ S.V := by
    change S.back (S.Z (D.π y)) ∈ S.V
    rwa [S.undo _ hy]
  exact D.lift h ((projection_good 1 z).subtract ((S.good_c hm).comp h)) (S.here hm)

theorem coordinates (hy : D.π y ∈ S.V) (v : H (B.chart y).dim) :
    plainD B (S.Z ∘ D.π) y v = 0 → plainD B S.W y v = 0 → v = 0 := by
  apply detect ((S.good _ hy).comp (D.reg y)) (S.good_W hy) (S.restore_good hy)
  filter_upwards [D.reg.continuous.continuousAt.eventually (S.V.isOpen.mem_nhds hy)]
    with z hz using S.packed hz

theorem zero_F : S.F x = 0 := sub_self _

/-- Isolation is only required for the function F itself. Its derivative
may have a zero of arbitrary order at the center. -/
theorem isolated [PreconnectedSpace X] (hn : ¬ D.HasSection) :
    ∀ᶠ t in 𝓝 x, S.F t = 0 → t = x := by
  have hb : S.back (S.Z x) = x := S.undo _ S.mem
  have hh : AnalyticAt ℂ (S.F ∘ S.back) (S.Z x) :=
    line_good.mp ((S.good_F (t := S.back (S.Z x)) (by rw [hb];exact S.mem)).comp
      (S.inv _ S.mem))
  have ht := (S.good _ S.mem).continuousAt
  rcases hh.eventually_eq_zero_or_eventually_ne_zero with e|e
  · exfalso
    apply S.P.active hn (S.inside S.mem)
    filter_upwards [ht.eventually e,S.V.isOpen.mem_nhds S.mem] with t he hm
    rw [comp_apply,S.undo _ hm] at he
    exact sub_eq_zero.mp he
  rw [eventually_nhdsWithin_iff] at e
  filter_upwards [ht.eventually e,S.V.isOpen.mem_nhds S.mem] with t he hm h
  by_contra h'
  apply he
  · show S.Z t ≠ S.Z x
    intro h₀
    exact h' ((S.undo _ hm).symm.trans ((congrArg S.back h₀).trans hb))
  rwa [comp_apply,S.undo _ hm]

end Frame
end Gauge

end
end ANNS.ChapterV.Affine
