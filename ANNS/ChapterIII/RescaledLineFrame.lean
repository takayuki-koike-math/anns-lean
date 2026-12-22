module

public import ANNS.ChapterIII.ChernTransport
public import ANNS.ChapterIII.CorrectedLineWeight
public import ANNS.ChapterIII.FrameSections

/-! # ANNS III.2.131. Rescale the entire local basis by the exponential of half a holomorphic logarithm -/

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

variable (a : L.Display) {D : Opens X} (i : D ≤ a.base)
    (u : X → ℂ) (r : ∀ y ∈ D, A.Good u y)

def factor (x : X) := Complex.exp (u x / 2)

theorem factor_good {x : X} (hx : x ∈ D) (hr : ∀ y ∈ D, A.Good u y) :
    A.Good (factor u) x := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z/2)) (u x) :=
    analyticAt_id.div_const.cexp
  exact (hr x hx).postcomp ha

def scaled : L.Frame D where
  basis y := (a.frame.basis ⟨y.val,a.valid (i y.property)⟩).map
    (LinearEquiv.smulOfNeZero ℂ (V y.val) (factor u y.val) (Complex.exp_ne_zero _))
  sections j := by
    apply (L.section_iff _).mpr
    intro x hx
    have he : L.Good (fun y ↦ factor u y • a.frame.write y (Pi.single j 1)) x :=
      L.predicate.smul (factor_good u hx r) (a.frame.column_good (a.valid (i hx)) j)
    apply Atlas.RegularAt.congr he
    filter_upwards [D.isOpen.eventually_mem hx] with y hy
    change y ∈ D at hy
    apply congrArg (fun v : V y ↦ (⟨y,v⟩ : TotalSpace (H 1) V))
    rw [extend,dite_eq_left hy,Module.Basis.map_apply,a.frame.column (a.valid (i hy))]
    rfl

def adjustedFrame : L.Display where
  chart := a.chart
  admitted := a.admitted
  T := D
  frame := scaled a i u r
  base := D
  source := fun _ hx ↦ a.source (i hx)
  valid := le_rfl

theorem scaled_basis {x : X} (hx : x ∈ D) :
    (adjustedFrame a i u r).basisVector x 0 = factor u x • a.basisVector x 0 := by
  rw [Display.basisVector,Display.basisVector,(adjustedFrame a i u r).frame.column hx,
    a.frame.column (a.valid (i hx))]
  exact Module.Basis.map_apply _ _ _

theorem scaled_weight {x : X} (hx : x ∈ D) :
    h.weight (adjustedFrame a i u r) x = h.weight a x - (u x).re := by
  have hc : a.coefficient (adjustedFrame a i u r) 0 0 x = factor u x := by
    change a.frame.read x ((adjustedFrame a i u r).basisVector x 0) 0 = _
    rw [scaled_basis a i u r hx,Display.basisVector,map_smul,a.frame.read_write (a.valid (i hx)),
      Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  rw [h.weight_change a _ (i hx) hx,hc,factor,Complex.norm_exp,sq,← Real.exp_add,Real.log_exp]
  simp [Complex.div_ofNat_re]

theorem adjusted_frames (f : Sections A ⊤ 0 0) (hr : bar f = f)
    (e : curvature h = Complex.I • hessian f) (x : X) :
    ∃ d : L.Display, x ∈ d.T ∧ d.T ≤ d.base ∧
      ∀ y ∈ d.T, h.weight d y = 2 * Real.pi * (valueFunction f y).re := by
  obtain ⟨c,hc⟩ := L.displays_cover x
  obtain ⟨W,hw,ho,_,hwc,u,hu,he⟩ :=
    (A.proposition_2_77 _ c.base.isOpen).mp (pluri_weight h c f hr e) x hc
  let D : Opens X := ⟨W,ho⟩
  have j : D ≤ c.base := hwc
  refine ⟨adjustedFrame c j u hu,hw,le_rfl,?_⟩
  intro y hy
  rw [scaled_weight h c j u hu hy,← he y hy,adjusted,sub_sub_cancel]

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
