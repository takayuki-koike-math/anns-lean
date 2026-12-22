module

public import ANNS.ChapterIII.KazamaScalarEvaluation
public import ANNS.ChapterIII.SmoothFunctionAction
public import ANNS.ChapterIII.PluriharmonicSmooth
public import ANNS.ChapterIII.PluriharmonicParts

/-! # ANNS III.2.203. Pluriharmonic functions are precisely the kernel of the smooth Hessian -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open scoped ContDiff TensorProduct
open Filter Set
variable {x : X} {f g : X → ℂ}

open Bidegree.WithFrame.Connection
variable {v : Sections A U 0 0}
variable (hf : (line A).SmoothOn U f)

def columns (a : (line A).Display) (ha : a.base ≤ U) : Column a.domain 1 :=
  fun _ => Connection.scalar a.domain (hf.read ⟨a,ha⟩)

theorem columns_change (a b : (line A).Display) (ha : a.base ≤ U) (hb : b.base ≤ U)
    (i : a.base ≤ b.base) :
    columns hf a ha = (standard a).transform (standard b) i (columns hf b hb) := by
  funext j
  rw [Subsingleton.elim j 0,standard_form a b]
  unfold columns
  rw [hf.change a b ha hb i,← pull_scalar]
  rfl

def asForm : Sections A U 0 0 := by
  refine ⟨fun z => z.val.transform (standard z.val) le_rfl (columns hf z.val z.property),?_,?_⟩
  · intro a b ha hb i
    change a.transform (standard a) le_rfl (columns hf a ha) =
      a.transform b i (b.transform (standard b) le_rfl (columns hf b hb))
    rw [columns_change hf a b ha hb i,Display.transform_comp,Display.transform_comp]
  intro a ha j
  exact a.transform_degree (standard a) le_rfl (v := columns hf a ha)
    (fun _ => scalar_degree (hf.read ⟨a,ha⟩)) j

theorem asForm_rep : Represents (asForm hf) f := by
  intro a ha x hx
  have h : coeff a ha (asForm hf) = Connection.scalar a.domain (hf.read ⟨a,ha⟩) :=
    congrFun ((standard a).transform_self (columns hf a ha)) 0
  rw [h,scalar_eval,hf.read_eq _ (a.to_domain hx),a.e.left_inv (a.source hx),unitForm_apply]

theorem smooth_pluri (h : A.PluriharmonicOn f U) : (line A).SmoothOn U f := by
  intro a z hz
  have h₀ := h.smooth U.isOpen a.val.admitted (a.val.source (a.val.from_domain hz))
    (a.property (a.val.from_domain hz))
  rw [a.val.e.right_inv hz.1] at h₀
  exact h₀.contDiffWithinAt

theorem Represents.pluri_iff (h : Represents v f) :
    A.PluriharmonicOn f U ↔ hessian v = 0 := by
  have key (a : (line A).Display) (ha : a.base ≤ U) {x : X} (hx : x ∈ a.base) :
      A.PluriharmonicAt f x ↔ evaluate a.domain (a.e x) (coeff a ha (hessian v)) = 0 := by
    rw [Atlas.pluri_iff a.admitted (a.source hx),hessian,LinearMap.comp_apply,
      coeff_hol,coeff_anti,← read_column,scalar_eq,← Pluriharmonic.forms_iff _ (a.to_domain hx)]
    have e : (readZero v a ha).val =ᶠ[𝓝 (a.e x)] f ∘ a.e.symm :=
      (a.domain.isOpen.eventually_mem (a.to_domain hx)).mono fun _ hz => h.read a ha hz
    exact ⟨fun t => Pluriharmonic.At.congr t e.symm,fun t => t.congr e⟩
  constructor
  · intro hp
    apply coeff_ext
    intro a ha
    rw [map_zero]
    apply evaluate_ext
    intro z hz
    rw [map_zero]
    have e := (key a ha (a.from_domain hz)).mp (hp _ (ha (a.from_domain hz)))
    rwa [a.e.right_inv hz.1] at e
  intro hv x hx
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  apply (key (a.cut U) (a.cut_in U) ⟨ha,hx⟩).mpr
  rw [hv,map_zero,map_zero]

theorem form_of_pluri (h : A.PluriharmonicOn f U) :
    ∃ v : Sections A U 0 0, Represents v f ∧ hessian v = 0 :=
  let t := asForm_rep (smooth_pluri h)
  ⟨_,t,t.pluri_iff.mp h⟩

end ANNS.ChapterIII.Kazama.Potentials
