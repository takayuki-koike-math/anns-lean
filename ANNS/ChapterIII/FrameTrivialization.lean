module

public import ANNS.ChapterIII.FrameMatrix

/-! # ANNS III.2.11. Holomorphic trivialization from a local frame -/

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

namespace Frame

variable {P} {T : Opens X} (e : P.Frame T)

def forward (z : TotalSpace (H r) V) : X × H r := (z.proj, e.read z.proj z.snd)

def back (w : X × H r) : TotalSpace (H r) V := ⟨w.1,e.write w.1 w.2⟩

theorem forward_hol {z : TotalSpace (H r) V} (hz : z.proj ∈ T) :
    P.total.RegularAt (A.prod (plain r)) e.forward z := by
  obtain ⟨i,hi⟩ := P.cover z.proj
  have h := ((e.to_good hz (i := i) hi).comp (F := π (H r) V)
    (P.projection z)).clm_apply (P.coeff_good (i := i) hi)
  apply (P.projection z).pair (regular_plain.mpr (h.congr ?_))
  filter_upwards [(P.projection z).1.eventually
    ((P.e i).open_baseSet.eventually_mem hi)] with w hw
  exact congrArg (e.read w.proj) (P.write_read (i := i) hw _)

theorem back_hol {w : X × H r} (hw : w.1 ∈ T) :
    (A.prod (plain r)).RegularAt P.total e.back w := by
  obtain ⟨i,hi⟩ := P.cover w.1
  apply (P.regular_iff (f := e.back) (i := i) hi).mpr
  exact ⟨Atlas.fst A (plain r) w, ((e.from_good hw (i := i) hi).comp (F := Prod.fst)
    (Atlas.fst A (plain r) w)).clm_apply (regular_plain.mp (Atlas.snd A (plain r) w))⟩

def trivialization : Trivialization (H r) (π (H r) V) where
  toFun := e.forward
  invFun := e.back
  source := TotalSpace.proj ⁻¹' (T : Set X)
  target := (T : Set X) ×ˢ univ
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' _ h := h.1
  left_inv' z h := congrArg (fun v : V z.proj ↦ (⟨z.proj,v⟩ : TotalSpace (H r) V))
    (e.write_read h z.snd)
  right_inv' w h := Prod.ext rfl (e.read_write h.1 w.2)
  open_source := T.isOpen.preimage P.projection.continuous
  open_target := T.isOpen.prod isOpen_univ
  continuousOn_toFun z h := (e.forward_hol (z := z) h).1.continuousWithinAt
  continuousOn_invFun w h := (e.back_hol (w := w) h.1).1.continuousWithinAt
  baseSet := T
  open_baseSet := T.isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem linear : e.trivialization.IsLinear ℂ :=
  ⟨fun x _ ↦ ⟨map_add (e.read x),map_smul (e.read x)⟩⟩

theorem charts : ChartPair A P.total e.trivialization :=
  ⟨fun _ h ↦ e.forward_hol h,fun _ h ↦ e.back_hol h.1⟩

end Frame

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
