module

public import ANNS.ChapterIII.ChernTransport
public import ANNS.ChapterIII.RealScalarDoubleLemma
public import ANNS.ChapterIII.PluriharmonicUniqueness
public import ANNS.ChapterIII.FrameSections
public import ANNS.ChapterIII.UnitaryFlatLines

/-! # ANNS III.2.131. Equal lengths force locally constant unitary changes of holomorphic frames -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


namespace Flatness
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 290000

variable [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1} (h : L.Metric)

open AnalyticGeometry AnalyticGeometry.SpaceBundle RankDescent BundleSections
open ANNS.ChapterII.Ringed.Descent.Frame
variable (a b : L.Display)

theorem norm_one {x : X} (ha : x ∈ a.base) (hb : x ∈ b.base)
    (e : h.weight a x = h.weight b x) : ‖a.coefficient b 0 0 x‖ = 1 := by
  have hn := norm_pos_iff.mpr (Metric.coeff_ne a b ha hb)
  have he := h.weight_change a b ha hb
  rw [← e] at he
  have hlog : Real.log (‖a.coefficient b 0 0 x‖ ^ 2) = 0 := by linarith only [he]
  have heq := Real.exp_log (sq_pos_of_pos hn)
  rw [hlog,Real.exp_zero] at heq
  nlinarith

theorem near_constant {f : X → ℂ} (hg : A.Good f x) (he : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have hn := norm_ne_zero_iff.mp (he.self_of_nhds ▸ one_ne_zero : ‖f x‖ ≠ (0:ℝ))
  apply hg.constant_near
  apply (hg.postcomp (analyticAt_id.inv hn)).congr
  exact he.mono fun _ hy ↦ Complex.inv_eq_conj hy

def atlasFrames (d : X → L.Display) (hd : ∀ x, x ∈ (d x).T) : Frames L.sheaf 1 where
  I := X
  U x := (d x).T
  cover := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hd x⟩)
  e x := Triv.reindex (d x).frame.basisChart.chart (Equiv.refl _)

theorem atlasFrame_entry (d : X → L.Display) (hd : ∀ x, x ∈ (d x).T) (i j : X)
    (p : ↥((d i).T ⊓ (d j).T)) :
    Flat.value (X := A.object) ((atlasFrames d hd).transition.matrix i j) p 0 0 =
      (d i).coefficient (d j) 0 0 p.val := by
  let e := atlasFrames d hd
  let T := (d i).T ⊓ (d j).T
  let l : T ≤ e.U i := inf_le_left
  let r : T ≤ e.U j := inf_le_right
  let v : H 1 := Pi.single 0 1
  let s := (d j).frame.basisChart.constantSection (T := T) inf_le_right v
  have hv : atPoint A.functions p ∘ (e.e j).coord r s = v :=
    (d j).frame.read_write p.property.2 v
  have he : (evaluate A.functions p (e.transition.g i j l r)).val *ᵥ v =
      (d i).frame.read p.val ((d j).frame.write p.val v) :=
    (congrArg (fun w ↦ (evaluate A.functions p (e.transition.g i j l r)).val *ᵥ w) hv.symm).trans
      ((funext (fun t ↦ (atPoint A.functions p).map_mulVec
        (e.transition.g i j l r).val ((e.e j).coord r s) t)).symm.trans
          (congrArg (fun w ↦ atPoint A.functions p ∘ w) (e.transition_coord i j l r s)))
  have hc := congrFun he 0
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_one,show v 0 = 1 from Pi.single_eq_same _ _,mul_one] at hc
  exact (Atlas.value (A := A) (W := T) ((e.transition.matrix i j).val 0 0) p).trans hc

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
