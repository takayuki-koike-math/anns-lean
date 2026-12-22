module

public import ANNSUedaBridge.ShiftedCycle
public import ANNSUedaBridge.GermChange

/-! # ANNS IV.1.40. Changing a Čech representative without any refinement relation. -/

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

theorem shift_class : E.toGerm (shifted b) = D.toGerm u := by
  let W (t : Fin D.size × Fin E.size) := D.trace t.1 ⊓ E.trace t.2
  have hw : iSup W = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨a,ha⟩ := D.covers p p.property
    obtain ⟨i,hi⟩ := E.covers p p.property
    exact Opens.mem_iSup.mpr ⟨(a,i),ha,hi⟩
  let r : Refinement (X := TopCat.of C) D.trace W := ⟨Prod.fst,fun _ => inf_le_left⟩
  let s : Refinement (X := TopCat.of C) E.trace W := ⟨Prod.snd,fun _ => inf_le_right⟩
  let v (t : Fin D.size × Fin E.size) : (convergent C).group (W t) :=
    ⟨fun p => ((b t.2).get t.1).val ⟨p.val.val,p.property⟩,
      AnalyticGerm.restrict ((b t.2).get t.1).property C⟩
  symm
  apply ((D.analytic u).eq_iff (E.analytic (shifted b)) hw r s).mpr
  exact ⟨fun t => -v t,fun t l p h k =>
    shift_equation b t.1 l.1 t.2 l.2 p h.1 k.1 h.2 k.2⟩

end Primitive

theorem transfer (u : D.cycles) (he : ∀ i,E.patch i ≤ iSup D.patch)
    (hv : ∀ i,AcyclicOne (E.patch i)) :
    ∃ v : E.cycles, E.toGerm v = D.toGerm u := by
  let b (i : Fin E.size) := Classical.choice (primitive_of_acyclic u (he i) (hv i))
  exact ⟨Primitive.shifted b,Primitive.shift_class b⟩

end Panels

end
end ANNS.ChapterIV.JetTopology
