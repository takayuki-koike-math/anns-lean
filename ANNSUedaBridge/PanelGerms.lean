module

public import ANNSUedaBridge.CycleFrechet
public import ANNSUedaBridge.ReducedKernels

/-! # ANNS IV.2.27. From functions with the compact-open topology to analytic stalks. -/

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

namespace Functions

def stalk (f : space U) (x : X) (h : x ∈ U) : Stalk x :=
  Main.scalarPointGerm U U.isOpen (lift f.val) (regular f) x h

theorem stalk_add (f g : space U) (h : x ∈ U) :
    stalk (f+g) x h = stalk f x h + stalk g x h := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [U.isOpen.mem_nhds h] with y hy
  exact (value (f+g) hy).trans ((map_add (ev (U := U) y hy) f g).trans
    (congrArg₂ (· + ·) (value f hy).symm (value g hy).symm))

theorem stalk_smul (z : ℂ) (f : space U) (h : x ∈ U) :
    stalk (z • f) x h = AnalyticGerm.constant x z * stalk f x h := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [U.isOpen.mem_nhds h] with y hy
  exact (value (z • f) hy).trans ((map_smul (ev (U := U) y hy) z f).trans
    (congrArg (z * ·) (value f hy).symm))

theorem stalk_relation {W : Opens X} {f : space U} {g : space V} {k : space W}
    {hf : x ∈ U} {hg : x ∈ V} {hk : x ∈ W}
    (h : ∀ y (hi : y ∈ U) (hj : y ∈ V) (ht : y ∈ W),
      ev y hi f + ev y hj g = ev y ht k) :
    stalk f x hf + stalk g x hg = stalk k x hk := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [U.isOpen.mem_nhds hf,V.isOpen.mem_nhds hg,W.isOpen.mem_nhds hk] with y hi hj ht
  exact (congrArg₂ (· + ·) (value f hi) (value g hj)).trans ((h y hi hj ht).trans (value k ht).symm)

end Functions

end
end ANNS.ChapterIV.JetTopology
