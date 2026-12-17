module

public import ANNS.ChapterIII.FormEncoding

/-! # ANNS III.2.17. Recover a holomorphic tensor section from a ∂̄-closed form. -/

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
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)

namespace Encoding

variable {P Q} (C : P.Encoding Q p)

theorem fiber (v : P.Kernel U p) (y : U) :
    ∃ w : W y.val, ∀ (a : P.Display), y.val ∈ a.base →
      ∀ i, C.read a y.val w i = Form.point v.val a y.val i := by
  obtain ⟨b,hb,_,h⟩ := C.cover U y.val y.property
  obtain ⟨w,hw⟩ := C.full b h y.val hb (Form.point v.val b y.val)
    (Form.point_degree v.val b hb y.property)
  refine ⟨w,fun a ha i ↦ ?_⟩
  rw [C.transform a b _ ha hb w i,hw,Form.point_change v.val a b ha hb y.property]

theorem recover (v : P.Kernel U p) : ∃ u : Q.HolSections U, C.realize u = v := by
  choose f hf using C.fiber v
  have hs : Q.IsSection U f := by
    apply (Q.section_iff f).mpr
    intro x hx
    obtain ⟨a,ha,hu,h⟩ := C.cover U x hx
    apply (C.good a h x ha _).mpr
    intro i d
    apply (Form.good_point a v.val v.property ha hx i d).congr
    filter_upwards [a.base.isOpen.eventually_mem ha] with y hy
    have e : Presentation.extend f y = f ⟨y,hu hy⟩ := Presentation.extend_eq f ⟨y,hu hy⟩
    rw [e]
    exact congrArg d (hf ⟨y,hu hy⟩ a hy i).symm
  refine ⟨⟨f,hs⟩,Subtype.ext (Form.point_ext ?_)⟩
  intro a x ha hx i
  exact (C.realize_apply _ a ha hx i).trans (hf ⟨x,hx⟩ a ha i)

theorem realize_injective : Function.Injective (C.realize (U := U)) := by
  intro s t he
  apply Subtype.ext
  funext y
  obtain ⟨a,ha,_,h⟩ := C.cover U y.val y.property
  apply C.injective a h y.val ha
  funext i
  rw [← C.realize_apply s a ha y.property i,← C.realize_apply t a ha y.property i,he]

def kernelEquiv (U : Opens X) : Q.HolSections U ≃ₗ[ℂ] P.Kernel U p :=
  LinearEquiv.ofBijective {
    toFun := C.realize
    map_add' := by
      intro s t
      apply Subtype.ext
      apply Form.point_ext
      intro a x ha hx i
      rw [C.realize_apply _ a ha hx]
      exact (congrFun (map_add (C.read a x) (s.val ⟨x,hx⟩) (t.val ⟨x,hx⟩)) i).trans
        (by rw [Pi.add_apply,← C.realize_apply s a ha hx i,← C.realize_apply t a ha hx i,
          ← Form.point_add]; rfl)
    map_smul' := by
      intro c s
      apply Subtype.ext
      apply Form.point_ext
      intro a x ha hx i
      rw [C.realize_apply _ a ha hx]
      exact (congrFun (map_smul (C.read a x) c (s.val ⟨x,hx⟩)) i).trans
        (by rw [Pi.smul_apply,← C.realize_apply s a ha hx i,← Form.point_smul]; rfl)
  } ⟨C.realize_injective,C.recover⟩

end Encoding

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
