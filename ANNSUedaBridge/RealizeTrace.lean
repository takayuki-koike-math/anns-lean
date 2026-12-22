module

public import ANNSUedaBridge.CycleSlice
public import ANNSUedaBridge.ShiftedCycle

/-! # ANNS IV.1.39–41. Realizing trace sections on a whole open union. -/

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

open Functions Panels
open scoped Panels Functions

namespace Panels
variable (D : Panels C)

variable (h : ∀ i,(D.patch i : Set X) ⊆ C)
    (c : Cycle (convergent C) D.trace)

/-- A section on the trace of an overlap is an actual function
when the patches are contained in the center. -/
def edgeSection (i j : Fin D.size) : (holomorphic X).group (D.patch i ⊓ D.patch j) := by
  let a (p : ↥(D.patch i ⊓ D.patch j : Opens X)) : ↥(D.trace i ⊓ D.trace j : Opens C) :=
    ⟨⟨p.val,h i p.property.1⟩,p.property⟩
  refine ⟨fun p => c.val i j (a p).val p.property.1 p.property.2,?_⟩
  intro p
  obtain ⟨Y,ho,hp,f,hf,he⟩ := (c.regular i j) (a p)
  exact ⟨Y,ho,hp,f,hf,fun q => he (a q)⟩

def realizeTrace : D.cycles := by
  let g := D.edgeSection h c
  refine ⟨fun i j => ofFunction _ (raw (g i j)) (raw_hol _),?_⟩
  intro i j k x hi hj hk
  change raw (g i j) x + raw (g j k) x = raw (g i k) x
  rw [raw_at (g i j) (x:=x) ⟨hi,hj⟩,raw_at (g j k) (x:=x) ⟨hj,hk⟩,
    raw_at (g i k) (x:=x) ⟨hi,hk⟩,← map_add]
  exact congrArg (AnalyticGerm.eval x) (c.add i j k ⟨x,h i hi⟩ hi hj hk)

theorem trace_class : D.toGerm (D.realizeTrace h c) = c.cohomology := by
  apply Cycle.class_eq (D.analytic (D.realizeTrace h c))
  intro i j p hi hj
  let W := D.patch i ⊓ D.patch j
  have hw : p.val ∈ W := ⟨hi,hj⟩
  refine Eq.trans ?_ (raw_germ (D.edgeSection h c i j) hw)
  let a := (D.realizeTrace h c).val i j
  change Main.scalarPointGerm W W.isOpen (lift a.val) (regular a) p.val hw = _
  refine eq_raw ?_
  filter_upwards [W.isOpen.mem_nhds hw] with y hy
  exact value a hy

end Panels

end
end ANNS.ChapterIV.JetTopology
