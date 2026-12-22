module

public import ANNS.ChapterIII.CurveAmbientCoordinates
public import ANNS.ChapterIII.DirectLocalExterior

/-! # ANNS III.2, (204). Arbitrary scalar forms in an ambient chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3490000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset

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
open Set Filter Function
variable {c d : OpenPartialHomeomorph X (H n)}
    (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (α : ChernProduct.ScalarForm A)

theorem base_value_change (a b : (line A).Display) (e : a.base ≤ b.base)
    {x : X} (hx : x ∈ a.base) :
    evaluate a.domain (a.e x) (read a α) =
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x))
        (evaluate b.domain (b.e x) (read b α)) := by
  unfold Pairing.read
  rw [α.change a b le_top le_top e]
  refine ((a.substitution b e).pullForm_apply _ (a.to_domain hx)).trans ?_
  rw [show a.coords b (a.e x) = b.e x from congrArg b.e (a.e.left_inv (a.source hx))]

def scalarCoeff (hc : A.Admits ⟨n,c⟩) (α : ChernProduct.ScalarForm A) (z : H n) :=
  evaluate (full hc).domain z (read (full hc) α)

theorem scalarCoeff_change {z : H n} (hz : z ∈ (c.symm.trans d).source) :
    scalarCoeff hc α z = Bidegree.back (Jacobian.hol (c.symm.trans d) z)
      (scalarCoeff hd α (c.symm.trans d z)) := by
  let x := c.symm z
  have hx : x ∈ (full hc).base := c.map_target hz.1
  have hy : x ∈ (full hd).base := hz.2
  let e := (full hc).cut (full hd).base
  have hx' : x ∈ e.base := ⟨hx,hy⟩
  have ht := base_value_change α e (full hd) ((full hc).cut_in _) hx'
  have hi := base_value_change α e (full hc) ((full hc).cut_le _) hx'
  change _ = Bidegree.back (Jacobian.hol ((full hc).coords (full hc)) ((full hc).e x))
    (evaluate (full hc).domain ((full hc).e x) (read (full hc) α)) at hi
  rw [Display.coords_self _ hx,back_one] at hi
  rw [hi] at ht
  change scalarCoeff hc α (c (c.symm z)) = Bidegree.back
    (Jacobian.hol (c.symm.trans d) (c (c.symm z))) (scalarCoeff hd α (d (c.symm z))) at ht
  rw [c.right_inv hz.1] at ht
  exact ht

def scalarAlt (k : ℕ) (hc : A.Admits ⟨n,c⟩) (α : ChernProduct.ScalarForm A) (z : H n) :
    H n [⋀^Fin k]→L[ℝ] ℂ := Bidegree.Frame.realize k (scalarCoeff hc α z)

theorem scalarAlt_smooth : ContDiffOn ℝ ∞ (scalarAlt k hc α) c.target :=
  (local_smooth (read (full hc) α)).mono (full_domain hc).ge

theorem scalarAlt_change {z : H n} (hz : z ∈ (c.symm.trans d).source) :
    scalarAlt k hc α z = (scalarAlt k hd α (c.symm.trans d z)).compContinuousLinearMap
      (fderiv ℝ (c.symm.trans d) z) := by
  have he : AnalyticAt ℂ (c.symm.trans d) z :=
    (Atlas.Pure.transition hc hd).forward _ hz
  rw [he.differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
  apply ContinuousAlternatingMap.ext
  intro u
  rw [scalarAlt,scalarCoeff_change hc hd α hz]
  exact (Bidegree.Frame.realize_pull (fderiv ℂ (c.symm.trans d) z) u
    (scalarCoeff hd α (c.symm.trans d z))).symm

theorem scalarAlt_add (β : ChernProduct.ScalarForm A) (z : H n) :
    scalarAlt k hc (plus α β) z = scalarAlt k hc α z + scalarAlt k hc β z := by
  unfold scalarAlt scalarCoeff
  change Bidegree.Frame.realize k (evaluate (full hc).domain z
    (read (full hc) α + read (full hc) β)) = _
  rw [map_add,map_add]
  rfl

theorem scalarAlt_d {z : H n} (hz : z ∈ c.target) :
    extDeriv (scalarAlt k hc α) z = scalarAlt (k+1) hc α.exterior z :=
  RegularIntegration.scalar_exterior k (read (full hc) α) ((full_domain hc).ge hz)

end ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset

