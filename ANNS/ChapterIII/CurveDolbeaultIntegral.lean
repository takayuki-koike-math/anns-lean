module

public import ANNS.ChapterIII.HodgeStokes
public import ANNS.ChapterIII.HermitianVolumeRegularity
public import ANNS.ChapterIII.TestWedge
public import ANNS.ChapterIII.HodgeDiamondBoundary
public import ANNS.ChapterIII.KahlerCurve
public import ANNS.ChapterIII.ExcessDolbeault
public import ANNS.ChapterIII.UnitaryLineCriterion

/-! # ANNS v1.2, III.2.141 and III.2.177. Integration in bidegree (1,1)

On a compact connected Riemann surface we test a curvature class by its
integral, using the top Dolbeault number and the global Stokes formula.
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
open ANNS.NonnegativeCohomology MeasureTheory
open scoped Topology Classical ComplexOrder

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
  {p q : ℕ} {b : A.Pure 1} (G : Fundamental.Metric b)

/-- A form with values in the trivial line, read in its canonical frame. -/
def scalar (v : Sections A ⊤ p q) : (line A).BaseForm ⊤ where
  val a := coeff a.val a.property v
  change a c ha hc e := by
    have h := congrFun (Form.change v (standard a) (standard c) ha hc e) 0
    rw [standard_form] at h
    exact h

theorem scalar_anti (u : Sections A ⊤ p q) : scalar (anti u) = Hodge.part .anti (scalar u) :=
  by
    have e : (scalar (anti u)).val = (Hodge.part .anti (scalar u)).val :=
      funext fun a ↦ coeff_anti a.val a.property u
    exact (show ∀ v w : (line A).BaseForm ⊤, v.val = w.val → v = w from by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl
      rfl) _ _ e


open OneOne HodgeVolume

theorem single_density {m : ℕ} (hm : m = 1) (M : Mat m) :
    density m (ppForm singleRow M) = M.det := by
  subst m
  rw [ppForm_top,map_smul,density_volume,smul_eq_mul,mul_one]
  simp [Positivity.value,singleRow,Matrix.one_apply]

theorem omega_value (x : X) : Hodge.value G (omegaForm G (line A) ⊤) x = 1 := by
  obtain ⟨a,hx⟩ := inside (line A) (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨a.val.e x,a.val.to_domain hx⟩
  have hd : a.val.dim = 1 := (Atlas.dim_eq a.val.admitted (a.val.source hx)).symm.trans (b x)
  rw [value_eq G _ a hx,localDensity,quotient,omega_val G a z,single_density hd]
  exact div_self ((a.val.baseMetric G).pos z z.property).det_pos.ne'

/-- A (1,1) form whose integral is the total Hermitian volume. -/
def volumeForm : Sections A ⊤ 1 1 := by
  let Ω := omegaForm G (line A) ⊤
  let v (a : (line A).Display) : Column a.domain 1 := fun _ ↦ Ω.val ⟨a,le_top⟩
  refine ⟨fun z ↦ z.val.transform (standard z.val) le_rfl (v z.val),?_,?_⟩
  · intro a c ha hc h
    have t : v a = (standard a).transform (standard c) h (v c) := by
      funext j
      rw [Subsingleton.elim j 0,standard_form a c]
      exact Ω.change a c ha hc h
    change a.transform (standard a) le_rfl (v a) =
      a.transform c h (c.transform (standard c) le_rfl (v c))
    rw [t,Display.transform_comp,Display.transform_comp]
  intro a ha i
  exact a.transform_degree (standard a) le_rfl (v := v a)
    (fun _ ↦ omega_type G (P := line A) ⟨a,le_top⟩) i

theorem scalar_volumeForm : scalar (volumeForm G) = omegaForm G (line A) ⊤ := by
  have e : (scalar (volumeForm G)).val = (omegaForm G (line A) ⊤).val := by
    funext a
    let v : Column a.val.domain 1 := fun _ ↦ (omegaForm G (line A) ⊤).val a
    exact congrFun ((standard a.val).transform_self v) 0
  exact (show ∀ v w : (line A).BaseForm ⊤, v.val = w.val → v = w from by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl
      rfl) _ _ e

theorem cycle_condition (b : A.Pure 1) (w : Sections A ⊤ 1 1) : anti w = 0 :=
  form_excess b (Or.inr (by decide)) _

def cycle (b : A.Pure 1) (w : Sections A ⊤ 1 1) :
    cycles ((line A).dbar ⊤ 1) 1 := ⟨w,cycle_condition b w⟩

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem carried (v : Sections A ⊤ p q) : Carried (scalar v) univ :=
  fun _ _ _ h ↦ False.elim (h trivial)

def evaluate : Sections A ⊤ p q →ₗ[ℂ] ℂ where
  toFun v := Hodge.integral G (scalar v)
  map_add' v w := by
    have he (y : X) : value G (scalar (v+w)) y =
        value G (scalar v) y + value G (scalar w) y := by
      obtain ⟨a,h⟩ := inside (line A) (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
      simp only [value_eq G _ a h,localDensity,quotient,scalar,map_add,add_div]
    unfold Hodge.integral
    simp_rw [he]
    exact integral_add (Carried.integrable G (carried v) isCompact_univ)
      (Carried.integrable G (carried w) isCompact_univ)
  map_smul' c v := by
    have he (y : X) : value G (scalar (c • v)) y = c • value G (scalar v) y := by
      obtain ⟨a,h⟩ := inside (line A) (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
      simp only [value_eq G _ a h,localDensity,quotient,scalar,map_smul,smul_eq_mul,mul_div_assoc]
    unfold Hodge.integral
    simp_rw [he]
    exact integral_smul _ _

theorem stokes_anti (u : Sections A ⊤ 1 0) : evaluate G (anti u) = 0 := by
  change Hodge.integral G (scalar (anti u)) = 0
  rw [scalar_anti]
  exact stokes_part G .anti (scalar u) (carried u) isCompact_univ

theorem eval_volume : evaluate G (volumeForm G) = ((dV G).real univ : ℂ) := by
  change Hodge.integral G (scalar _) = _
  rw [scalar_volumeForm,Hodge.integral]
  simp_rw [omega_value]
  rw [integral_const,Complex.real_smul,mul_one]

theorem eval_ne_zero [Nonempty X] : evaluate G (volumeForm G) ≠ 0 := by
  rw [eval_volume,Complex.ofReal_ne_zero]
  exact (measureReal_univ_pos (μ := dV G)).ne'

/-- Integration on the quotient by the image of ∂̄. -/
def traceMap : Dol (line A) 1 1 →ₗ[ℂ] ℂ :=
  (boundaries ((line A).dbar ⊤ 1) (fun _ s ↦ (line A).dbar_square s) 1).liftQ
    ((evaluate G).comp (cycles ((line A).dbar ⊤ 1) 1).subtype) (by
      rintro _ ⟨u,rfl⟩
      exact stokes_anti G u)

theorem trace_class (v : Sections A ⊤ 1 1) :
    traceMap G (classOf ((line A).dbar ⊤ 1) (fun _ s ↦ (line A).dbar_square s) 1
      (cycle b v)) = evaluate G v := rfl

theorem trace_surjective [Nonempty X] : Function.Surjective (traceMap G) := by
  intro z
  let u := classOf ((line A).dbar ⊤ 1) (fun _ s ↦ (line A).dbar_square s) 1
    (cycle b (volumeForm G))
  refine ⟨(z / evaluate G (volumeForm G)) • u, ?_⟩
  rw [map_smul,smul_eq_mul,show traceMap G u = _ from trace_class G _,div_mul_cancel₀ _ (eval_ne_zero G)]

variable [ConnectedSpace X]

theorem trace_injective : Function.Injective (traceMap G) := by
  let := b.charted
  let := ChartedSpace.locallyPathConnectedSpace (ComplexTangent.H 1) X
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  let := DeRham.finite_piece G (IsUnitaryFlat.trivial A 1).metric 1 1
  have hr : Module.finrank ℂ (Dol (line A) 1 1) = Module.finrank ℂ ℂ :=
    (DeRham.number_top G G.kahler_curve).trans (Module.finrank_self ℂ).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr (trace_surjective G)

/-- Integration detects the Dolbeault class of a top form. -/
theorem zero_iff (v : Sections A ⊤ 1 1) :
    evaluate G v = 0 ↔ ∃ u : Sections A ⊤ 1 0, anti u = v := by
  constructor
  · intro hz
    have hc := trace_injective G (((trace_class G v).trans hz).trans (map_zero _).symm)
    have hd : cycle b v ∈ boundaries ((line A).dbar ⊤ 1)
        (fun _ s ↦ (line A).dbar_square s) 1 :=
      (Submodule.Quotient.mk_eq_zero _).mp hc
    obtain ⟨u,e⟩ := hd
    exact ⟨u,congrArg Subtype.val e⟩
  rintro ⟨u,rfl⟩
  exact stokes_anti G u

theorem exact_of_zero (v : Sections A ⊤ 1 1) (hv : evaluate G v = 0) : Exact v := by
  obtain ⟨u,rfl⟩ := (zero_iff G v).mp hv
  exact (Smooth.exact_iff _).mpr ⟨u,0,form_excess b (Or.inl (by decide)) _,map_zero _,
    by rw [map_zero,add_zero]⟩


end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
