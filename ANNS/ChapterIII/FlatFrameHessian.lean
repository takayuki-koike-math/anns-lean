module

public import ANNS.ChapterIII.FlatCechPrimitive
public import ANNS.ChapterIII.FlatSectionValues
public import ANNS.ChapterIII.PluriharmonicParts
public import ANNS.ChapterIII.AtlasPluriharmonicSplit

/-! # ANNS V.4.7. Scalar pluriharmonicity in compatible frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open scoped Bundle ContDiff Manifold Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open Atlas Hodge IsUnitaryFlat Filter Set
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped TensorProduct Matrix
variable {u : P.IsUnitaryFlat} {v : P.Form W 0 0}

theorem HessianZero.column (h : HessianZero u v) (a : P.Display) (i : P.I)
    (e : (adapted a i).base ≤ W) (j : Fin r) :
    onForms (adapted a i).domain .hol
      (onForms (adapted a i).domain .anti (v.val ⟨adapted a i,e⟩ j)) = 0 := by
  have eq := congrArg (fun y : P.MixedForm W => y.val ⟨adapted a i,e⟩) h
  change holOp (u.metric.Γ (adapted a i)) ((P.dbar W 0 0 v).val ⟨adapted a i,e⟩) = 0 at eq
  rw [u.gamma_zero,holOp_apply,Matrix.zero_mulVec,add_zero] at eq
  exact congrFun eq j

theorem HessianZero.pluriharmonic (h : HessianZero u v) {s : ∀ y : W, V y.val}
    (hs : P.Represents s v) {i : P.I} (hw : W ≤ P.U i) (j : Fin r)
    {f : X → ℂ} (hf : ∀ x (hx : x ∈ W), f x = P.read i x (s ⟨x,hx⟩) j) :
    A.PluriharmonicOn f W := by
  intro x hx
  obtain ⟨a,ha⟩ := P.displays_cover x
  let d := a.cut W
  let c := adapted d i
  have hc : x ∈ c.base := ⟨⟨ha,hx⟩,hw hx⟩
  have e : c.base ≤ W := inf_le_left.trans (a.cut_in W)
  obtain ⟨t,ht⟩ := zero_form.mp (v.property.2 c e j)
  have he : t.val =ᶠ[𝓝 (c.e x)] f ∘ c.e.symm := by
    filter_upwards [c.domain.isOpen.eventually_mem (c.to_domain hc)] with z hz
    have eq := DeRham.value_in_frame hs d i e j ht (c.from_domain hz)
    change t.val (c.e (c.e.symm z)) = _ at eq
    rw [c.e.right_inv hz.1] at eq
    exact eq.trans (hf _ (e (c.from_domain hz))).symm
  rw [Atlas.pluri_iff c.admitted (c.source hc)]
  apply Pluriharmonic.At.congr _ he
  apply (Pluriharmonic.forms_iff t (c.to_domain hc)).mpr
  have hh : onForms c.domain .hol (onForms c.domain .anti (Connection.scalar c.domain t)) = 0 := by
    rw [ht]
    exact h.column d i e j
  rw [scalar_eq] at hh
  rw [hh,map_zero]

end ANNS.ChapterIII.FlatPrimitive
