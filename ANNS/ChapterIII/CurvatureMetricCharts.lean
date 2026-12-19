module

public import ANNS.ChapterIII.SmoothCurrentComparison
public import ANNS.ChapterIII.ClosedHessianForm
public import ANNS.ChapterIII.CentralLineEnergy

/-! # ANNS III.2.119. Curvature matrices in arbitrary coordinates and local holomorphic frames -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Fundamental

theorem pp_back (a c : P.Display) (e : a.base ≤ c.base)
    {z : H a.dim} (hz : z ∈ a.domain) :
    ppForm singleRow (curvatureMatrix h a z) =
      Bidegree.back (Jacobian.hol (a.coords c) z)
        (ppForm singleRow (curvatureMatrix h c (a.coords c z))) := by
  have hw : a.coords c z ∈ c.domain := (a.substitution c e).map hz
  rw [curvature_pp h a ⟨z,hz⟩,curvature_pp h c ⟨_,hw⟩,h.lineTheta_change a c e,
    map_smul,map_smul,map_smul]
  exact congrArg (Complex.I • ·) ((a.substitution c e).pullForm_apply (h.lineTheta c) hz)

theorem pp_overlap (a c : P.Display) (ha : x ∈ a.base) (hc : x ∈ c.base) :
    ppForm singleRow (curvatureMatrix h a (a.e x)) =
      Bidegree.back (Jacobian.hol (a.coords c) (a.e x))
        (ppForm singleRow (curvatureMatrix h c (c.e x))) := by
  let d := a.cut c.base
  have hd : x ∈ d.base := ⟨ha,hc⟩
  have H (w : P.Display) (hw : d.base ≤ w.base) :
      ppForm singleRow (curvatureMatrix h d (d.e x)) =
        Bidegree.back (Jacobian.hol (a.coords w) (a.e x))
          (ppForm singleRow (curvatureMatrix h w (w.e x))) := by
    rw [pp_back h d w hw (d.to_domain hd),Display.coords,Function.comp_apply,
      d.e.left_inv (d.source hd)]
    rfl
  have hx := H a (a.cut_le _)
  rw [a.coords_self ha,back_one] at hx
  exact hx.symm.trans (H c (a.cut_in _))

variable (b : A.Pure n) {c : OpenPartialHomeomorph X (H n)}
   (hc : A.Admits ⟨n,c⟩) {S : Opens X} (e : P.Frame S)

theorem matrixIn_curvature {z : H n} (hz : z ∈ (P.display ⟨n,c⟩ hc e).domain) :
    b.matrixIn (centralCurvature h b) c z =
      curvatureMatrix h (P.display ⟨n,c⟩ hc e) z := by
  let a := P.display ⟨n,c⟩ hc e
  let y := c.symm z
  have hy : y ∈ a.base := a.from_domain hz
  have ha : a.e y = z := c.right_inv hz.1
  have hp := pp_overlap h a (Metric.center P b y).val hy (Metric.center_mem P b y)
  rw [ha] at hp
  apply ppForm_single_injective
  rw [Pure.matrixIn,← back_oneOne]
  exact hp.symm

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
