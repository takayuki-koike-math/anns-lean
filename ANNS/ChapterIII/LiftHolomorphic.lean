module

public import ANNS.ChapterIII.LiftCharts

/-! # ANNS III.2.3(ii). Holomorphic lifting and uniqueness of the complex structure -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Lift

variable (B : Atlas Y) (h : IsLocalHomeomorph F)

theorem lift {g : Z → X} {z : Z} (hc : ContinuousAt g z)
    (hg : C.RegularAt B (F ∘ g) z) : C.RegularAt (atlas B h) g z := by
  refine ⟨hc,?_⟩
  apply hg.2.congr
  exact Eventually.of_forall fun w ↦ (coord B h (g z) _).symm

theorem lift_iff {g : Z → X} {z : Z} (hc : ContinuousAt g z) :
    C.RegularAt (atlas B h) g z ↔ C.RegularAt B (F ∘ g) z :=
  ⟨fun hg ↦ ((projection B h) (g z)).comp hg,lift B h hc⟩

theorem inverse (p : X) {y : Y} (hy : y ∈ (h.localInverseAt p).source) :
    B.RegularAt (atlas B h) (h.localInverseAt p) y := by
  apply lift B h ((h.localInverseAt p).continuousAt hy)
  apply (identity B y).congr
  filter_upwards [(h.localInverseAt p).open_source.mem_nhds hy] with z hz
  exact (h.apply_localInverseAt_of_mem hz).symm

def LocalBiholo (A : Atlas X) : Prop :=
  A.Regular B F ∧ ∀ x, B.RegularAt A (h.localInverseAt x) (F x)

theorem localBiholo : LocalBiholo B h (atlas B h) :=
  ⟨projection B h,fun p ↦ inverse B h p h.apply_self_mem_localInverseAt_source⟩

theorem unique {D : Atlas X} (hd : LocalBiholo B h D) : D.Equivalent (atlas B h) := by
  refine ⟨fun x ↦ lift B h continuousAt_id (hd.1 x),fun x ↦ ?_⟩
  apply ((hd.2 x).comp (projection B h x)).congr
  filter_upwards [(h.localInverseAt x).open_target.mem_nhds h.self_mem_localInverseAt_target]
    with z hz
  exact (congrArg (h.localInverseAt x) (congrFun (h.localInverseAt_symm x) z).symm).trans
    ((h.localInverseAt x).right_inv hz)

theorem pure (hb : B.Pure n) : (atlas B h).Pure n := fun x ↦ hb (F x)

theorem reflects : (atlas B h).Reflects B F := by
  intro x u hu
  have hi := inverse B h x h.apply_self_mem_localInverseAt_source
  have hc : (atlas B h).Good (u ∘ F) (h.localInverseAt x (F x)) := by
    rw [h.localInverseAt_apply_self]
    exact hu
  apply (hc.comp hi).congr
  filter_upwards [(h.localInverseAt x).open_source.mem_nhds h.apply_self_mem_localInverseAt_source]
    with z hz
  exact congrArg u (h.apply_localInverseAt_of_mem hz)

end Lift

end Atlas

end ANNS.ChapterIII.ComplexGeometry
