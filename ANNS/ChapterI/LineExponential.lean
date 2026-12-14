module

public import ANNS.ChapterI.GaugeClassification
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.PartitionOfUnity

/-! # The normalized exponential sequence on contractible sets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open unitInterval
variable {Y : Type*} [TopologicalSpace Y]

def period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def Exp (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp (z * period)) (Complex.exp_ne_zero _)

@[simp] theorem exp_zero : Exp 0 = 1 := by ext; simp [Exp]

theorem exp_add (z w : ℂ) : Exp (z+w) = Exp z * Exp w := by
  apply Units.ext
  simp [Exp,add_mul,Complex.exp_add]

theorem exp_sub (z w : ℂ) : Exp (z-w) = Exp z / Exp w := by
  apply Units.ext
  simp [Exp,sub_mul,Complex.exp_sub,div_eq_mul_inv]

theorem exp_one_iff (z : ℂ) : Exp z = 1 ↔ ∃ n : ℤ,z = n := by
  rw [Units.ext_iff]
  change Complex.exp (z*period) = 1 ↔ _
  rw [Complex.exp_eq_one_iff]
  exact exists_congr fun n ↦ mul_left_inj' period_ne

@[simp] theorem exp_int (n : ℤ) : Exp n = 1 := (exp_one_iff _).mpr ⟨n,rfl⟩

theorem exp_surjective : Surjective Exp := by
  intro z
  refine ⟨Complex.log z.val / period, Units.ext ?_⟩
  change Complex.exp (_ / period * period) = _
  rw [div_mul_cancel₀ _ period_ne,Complex.exp_log z.ne_zero]

@[fun_prop] theorem continuous_Exp : Continuous Exp := by
  apply Units.continuous_iff.mpr
  have h : Continuous (fun z : ℂ ↦ Complex.exp (z * period)) := by fun_prop
  exact ⟨h,h.inv₀ (fun _ ↦ Complex.exp_ne_zero _)⟩

abbrev Nonzero := {z : ℂ // z ≠ 0}
def nz (z : ℂˣ) : Nonzero := ⟨z,z.ne_zero⟩

@[fun_prop] theorem continuous_nz : Continuous nz :=
  Units.continuous_val.subtype_mk _

def cover (z : ℂ) : Nonzero := ⟨Complex.exp z,Complex.exp_ne_zero z⟩

theorem cov : IsCoveringMap cover := Complex.isCoveringMap_exp

theorem cover_period (z : ℂ) : cover (z * period) = nz (Exp z) := rfl

theorem log_lift (H : I × Y → ℂˣ) (hc : Continuous H)
    (b : ℂ) (he : ∀ y, H (0,y) = Exp b) :
    ∃ L : I × Y → ℂ,Continuous L ∧ (∀ z,Exp (L z) = H z) ∧ ∀ y,L (0,y) = b := by
  let F : C(I × Y,Nonzero) := ⟨nz ∘ H,continuous_nz.comp hc⟩
  let u : C(Y,ℂ) := ContinuousMap.const _ (b * period)
  have h : ∀ y,F (0,y) = cover (u y) := fun y ↦ congrArg nz (he y)
  let V := cov.liftHomotopy F u h
  refine ⟨fun z ↦ V z / period,V.continuous.div_const _,fun z ↦ ?_,fun y ↦ ?_⟩
  · have e : cover (V z) = nz (H z) := congrFun (cov.liftHomotopy_lifts F u h) z
    apply Units.ext
    change Complex.exp (V z / period * period) = _
    rw [div_mul_cancel₀ _ period_ne]
    exact congrArg Subtype.val e
  · change cov.liftHomotopy F u h (0,y) / period = b
    rw [cov.liftHomotopy_zero]
    exact mul_div_cancel_right₀ _ period_ne

theorem contract (Y : Type*) [TopologicalSpace Y] [ContractibleSpace Y] :
    ∃ (b : Y) (H : I × Y → Y),Continuous H ∧ (∀ y,H (0,y) = b) ∧ ∀ y,H (1,y) = y := by
  obtain ⟨b,⟨h⟩⟩ := id_nullhomotopic Y
  exact ⟨b,h.symm,h.symm.continuous,h.symm.apply_zero,h.symm.apply_one⟩

theorem logarithm [ContractibleSpace Y] {f : Y → ℂˣ} (hf : Continuous f) :
    ∃ L : Y → ℂ,Continuous L ∧ ∀ y,Exp (L y) = f y := by
  obtain ⟨b,H,h,h₀,h₁⟩ := contract Y
  obtain ⟨a,ha⟩ := exp_surjective (f b)
  obtain ⟨V,hv,he,_⟩ := log_lift (f ∘ H) (hf.comp h) a
    (fun y ↦ (congrArg f (h₀ y)).trans ha.symm)
  exact ⟨fun y ↦ V (1,y),hv.comp (continuous_const.prodMk continuous_id),
    fun y ↦ (he _).trans (congrArg f (h₁ y))⟩

theorem integral_constant [PreconnectedSpace Y] {L : Y → ℂ} (h : Continuous L)
    (he : ∀ y,Exp (L y) = 1) (x y : Y) : L x = L y := by
  have hc : Continuous (fun z ↦ L z * period) := h.mul continuous_const
  have e : cover ∘ (fun z ↦ L z * period) = fun _ ↦ nz 1 :=
    funext fun z ↦ congrArg nz (he z)
  exact (mul_left_inj' period_ne).mp (cov.const_of_comp hc (fun a b ↦ (congrFun e a).trans (congrFun e b).symm) x y)

theorem logarithm_on {U : Set Y} (h : U.Nonempty → ContractibleSpace U)
    {f : Y → ℂˣ} (hf : ContinuousOn f U) :
    ∃ L : Y → ℂ,ContinuousOn L U ∧ ∀ y ∈ U,Exp (L y) = f y := by
  rcases U.eq_empty_or_nonempty with rfl|hU
  · exact ⟨fun _ ↦ 0,continuousOn_const,fun _ h ↦ h.elim⟩
  let : ContractibleSpace U := h hU
  obtain ⟨V,hv,he⟩ := logarithm (continuousOn_iff_continuous_domRestrict.mp hf)
  let L : Y → ℂ := fun y ↦ if h : y ∈ U then V ⟨y,h⟩ else 0
  have eq (y : U) : L y = V y := dite_eq_left y.property
  exact ⟨L,continuousOn_iff_continuous_domRestrict.mpr (show Continuous (fun y : U ↦ L y) by rwa [funext eq]),
    fun y hy ↦ (congrArg Exp (eq ⟨y,hy⟩)).trans (he ⟨y,hy⟩)⟩

theorem integral_on {U : Set Y} (h : IsPreconnected U)
    {L : Y → ℂ} (hc : ContinuousOn L U) (he : ∀ y ∈ U, Exp (L y) = 1)
    {x y : Y} (hx : x ∈ U) (hy : y ∈ U) : L x = L y := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp h
  exact integral_constant (continuousOn_iff_continuous_domRestrict.mp hc)
    (fun a ↦ he _ a.property) ⟨x,hx⟩ ⟨y,hy⟩

end ANNS.LineClass
