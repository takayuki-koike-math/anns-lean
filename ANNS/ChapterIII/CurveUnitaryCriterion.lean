module

public import ANNS.ChapterIII.CurveDolbeaultIntegral

/-! # ANNS v1.2, (196) and III.2.177. Zero curvature integral and unitary flatness

The analytic argument takes an arbitrary Hermitian metric on the given bundle.
The mass on the curve is the integral of the normalized Chern form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 270000

open CategoryTheory TopologicalSpace Opposite Set
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open Dolbeault Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth
open AnalyticGeometry.Potentials.FlatLines MeasureTheory
open scoped Topology Classical

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
  {p q : ℕ} {b : A.Pure 1} (G : Fundamental.Metric b)

theorem scalar_hol (u : Sections A ⊤ p q) : scalar (hol u) = Hodge.part .hol (scalar u) := by
  have e : (scalar (hol u)).val = (Hodge.part .hol (scalar u)).val :=
    funext fun a ↦ coeff_hol a.val a.property u
  exact (show ∀ v w : (line A).BaseForm ⊤, v.val = w.val → v = w from by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl
      rfl) _ _ e

variable (L : HolBundle.Object A 1) (h : L.data.Metric)

theorem value_curvature (x : X) :
    Hodge.value G (scalar (Flatness.curvature h)) x =
      Hodge.value G (L.data.asBase (h.chernReal ⊤)) x := by
  obtain ⟨a,hx⟩ := L.data.displays_cover x
  rw [Hodge.value_eq G _ ⟨Flatness.sameChart a,le_top⟩ hx, Hodge.value_eq G _ ⟨a,le_top⟩ hx]
  have e := (Flatness.curvature_coeff h (Flatness.sameChart a)).trans
    (Flatness.transfer_read a (h.chernReal ⊤))
  simp only [localDensity,scalar,e]
  rfl

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem stokes_hol (u : Sections A ⊤ 0 1) : evaluate G (hol u) = 0 := by
  change Hodge.integral G (scalar (hol u)) = 0
  rw [scalar_hol]
  exact stokes_part G .hol (scalar u) (carried u) isCompact_univ

theorem zero_of_exact (v : Sections A ⊤ 1 1) (hv : Exact v) : evaluate G v = 0 := by
  obtain ⟨u,w,_,_,rfl⟩ := (Smooth.exact_iff _).mp hv
  rw [map_add,stokes_anti,stokes_hol,add_zero]

theorem evaluate_curvature :
    evaluate G (Flatness.curvature h) = Hodge.integral G (L.data.asBase (h.chernReal ⊤)) := by
  change Hodge.integral G _ = _
  unfold Hodge.integral
  exact integral_congr_ae (Filter.Eventually.of_forall (value_curvature G L h))

variable [SecondCountableTopology X]

/-- A unitary flat line bundle has curvature integral zero in every metric. -/
theorem integral_of_flat (hf : HasFlatStructure L) :
    Hodge.integral G (L.data.asBase (h.chernReal ⊤)) = 0 := by
  rw [← evaluate_curvature]
  exact zero_of_exact G _ (Flatness.curvature_exact h (Flatness.flat_implies_zero L hf))

variable [ConnectedSpace X]

omit [SecondCountableTopology X] in
theorem potential_of_integral_zero
    (hz : Hodge.integral G (L.data.asBase (h.chernReal ⊤)) = 0) :
    ∃ f : Sections A ⊤ 0 0, bar f = f ∧ Flatness.curvature h = Complex.I • hessian f :=
  lemma_2_125_real G G.kahler_curve
    (exact_of_zero G _ ((evaluate_curvature G L h).trans hz)) (Flatness.curvature_real h)

/-- The degree-zero step of III.2.177 with degree evaluated as in (196).
The transition functions come from the corrected frames in III.2.131. -/
theorem unitary_iff_integral_zero :
    HasFlatStructure L ↔ Hodge.integral G (L.data.asBase (h.chernReal ⊤)) = 0 := by
  refine ⟨integral_of_flat G L h,fun hz ↦ ?_⟩
  obtain ⟨f,hr,he⟩ := potential_of_integral_zero G L h hz
  choose d hd hb hw using Flatness.adjusted_frames h f hr he
  exact Flatness.flat_of_equal h d hd hb fun i j x hi hj ↦ (hw i x hi).trans (hw j x hj).symm

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
