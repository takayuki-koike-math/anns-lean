module

public import ANNSUedaBridge.PatchShift
public import ANNSUedaBridge.AmbientScalar

/-! # ANNS IV.1.40. A holomorphic Čech cocycle on the new cover. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
open ANNS.ChapterII.OrderedCech
namespace Panels
variable {D E : Panels C} {W : Opens X}

namespace Primitive
variable {u : D.cycles} (b : ∀ j,Primitive u (E.patch j))

def shifted : E.cycles := by
  refine ⟨fun i j => ofFunction _ (raw ((b i).shift (b j))) (raw_hol _),?_⟩
  intro i j k x hi hj hk
  change raw ((b i).shift (b j)) x + raw ((b j).shift (b k)) x = raw ((b i).shift (b k)) x
  rw [raw_at ((b i).shift (b j)) (x := x) ⟨hi,hj⟩,
    raw_at ((b j).shift (b k)) (x := x) ⟨hj,hk⟩,
    raw_at ((b i).shift (b k)) (x := x) ⟨hi,hk⟩,← map_add]
  exact congrArg (AnalyticGerm.eval x) ((b i).shift_add (b j) (b k) x hi hj hk)

theorem shifted_at (i j : Fin E.size) (p : C) (hi : p.val ∈ E.patch i) (hj : p.val ∈ E.patch j) :
    (E.analytic (shifted b)).val i j p hi hj = (b i).shiftVal (b j) p.val hi hj := by
  let W := E.patch i ⊓ E.patch j
  have h : p.val ∈ W := ⟨hi,hj⟩
  refine Eq.trans ?_ (raw_germ ((b i).shift (b j)) h)
  let a := (shifted b).val i j
  change Main.scalarPointGerm W W.isOpen (lift a.val) (regular a) p.val h = _
  refine eq_raw ?_
  filter_upwards [W.isOpen.mem_nhds h] with y hy
  exact value a hy

theorem shift_equation (a d : Fin D.size) (i j : Fin E.size) (p : C)
    (ha : p.val ∈ D.patch a) (hd : p.val ∈ D.patch d)
    (hi : p.val ∈ E.patch i) (hj : p.val ∈ E.patch j) :
    (D.analytic u).val a d p ha hd - (E.analytic (shifted b)).val i j p hi hj =
      -germAt ((b j).get d) p.val ⟨hd,hj⟩ - -germAt ((b i).get a) p.val ⟨ha,hi⟩ := by
  rw [shifted_at,shift_at _ _ _ hi hj d hd,(b i).relation a d p.val ha hd hi]
  change stalk (u.val a d) p.val ⟨ha,hd⟩ - _ = _
  abel

end Primitive
end Panels

end
end ANNS.ChapterIV.JetTopology
