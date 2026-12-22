module

public import ANNS.ChapterIII.BranchScalarIntegral
public import ANNS.ChapterIII.FrameNaturality
public import ANNS.ChapterIII.ChartTestExists

/-! # ANNS III.2.142, (198)–(199). The alternating form in every full chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

variable {c d : OpenPartialHomeomorph X (H n)}
    (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (v : (line A).RealForms ⊤ k)

def full : (line A).Display where
  chart := ⟨n,c⟩
  admitted := hc
  T := ⊤
  frame := (line A).localFrame ()
  base := ⟨c.source,c.open_source⟩
  source := fun _ h => h
  valid := le_top

theorem full_domain : ((full hc).domain : Set (H (full hc).dim)) = c.target :=
  Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,c.map_target h⟩⟩

def coeff (hc : A.Admits ⟨n,c⟩) (v : (line A).RealForms ⊤ k) (z : H n) : Alg n :=
  evaluate (full hc).domain z (v.val ⟨full hc,le_top⟩)

theorem coeff_at {x : X} (hx : x ∈ c.source) :
    coeff hc v (c x) = realAt v (full hc) x :=
  (real_read _ _ le_top hx).symm

theorem coeff_change {z : H n} (hz : z ∈ (c.symm.trans d).source) :
    coeff hc v z = Bidegree.back (Jacobian.hol (c.symm.trans d) z)
      (coeff hd v (c.symm.trans d z)) := by
  let x := c.symm z
  have hx : x ∈ (full hc).base := c.map_target hz.1
  have hx' : x ∈ (full hd).base := hz.2
  have he := realAt_coords v ((full hc).cut (full hd).base) (full hd)
    ((full hc).cut_in _) (x:=x) ⟨hx,hx'⟩ trivial
  have hi := realAt_coords v ((full hc).cut (full hd).base) (full hc)
    ((full hc).cut_le _) (x:=x) ⟨hx,hx'⟩ trivial
  change _ = Bidegree.back (Jacobian.hol ((full hc).coords (full hc)) ((full hc).e x))
    (realAt v (full hc) x) at hi
  rw [Display.coords_self _ hx,back_one] at hi
  rw [hi,← coeff_at hc v (show x ∈ c.source from hx),
    ← coeff_at hd v (show x ∈ d.source from hx')] at he
  change coeff hc v (c (c.symm z)) = Bidegree.back
    (Jacobian.hol (c.symm.trans d) (c (c.symm z))) (coeff hd v (d (c.symm z))) at he
  rw [c.right_inv hz.1] at he
  exact he

def alt (hc : A.Admits ⟨n,c⟩) (v : (line A).RealForms ⊤ k) (z : H n) :
    H n [⋀^Fin k]→L[ℝ] ℂ := Bidegree.Frame.realize k (coeff hc v z)

theorem local_smooth (t : Local U) :
    ContDiffOn ℝ ∞ (fun z => Bidegree.Frame.realize k (evaluate U z t)) U := by
  induction t using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [evaluate_basic,map_smul]
    exact a.property.1.smul contDiffOn_const
  | add v w hv hw =>
    simp only [map_add]
    exact hv.add hw

theorem alt_smooth : ContDiffOn ℝ ∞ (alt hc v) c.target := by
  exact (local_smooth (v.val ⟨full hc,le_top⟩)).mono (full_domain hc).ge

theorem alt_change {z : H n} (hz : z ∈ (c.symm.trans d).source) :
    alt hc v z = (alt hd v (c.symm.trans d z)).compContinuousLinearMap
      (fderiv ℝ (c.symm.trans d) z) := by
  have he : AnalyticAt ℂ (c.symm.trans d) z :=
    (Atlas.Pure.transition hc hd).forward _ hz
  rw [he.differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
  apply ContinuousAlternatingMap.ext
  intro u
  rw [alt,coeff_change hc hd v hz]
  exact (Bidegree.Frame.realize_pull (fderiv ℂ (c.symm.trans d) z) u
    (coeff hd v (c.symm.trans d z))).symm


end ANNS.ChapterIII.ComplexGeometry.CurveMass