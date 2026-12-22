module

public import ANNS.ChapterIII.OhsawaFrame

/-! # ANNS III.2.194. Comparison of forms in local frames, including inverse, linearity and the holomorphic kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2640000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
open HolBundle.Presentation.Form

theorem convert_same (v : L.data.Form U p q) : convertForm F F v = v := by
  apply Subtype.ext
  funext a
  exact (Form.change v a.val (adapt F a).val a.property a.property le_rfl).symm

theorem convert_adapt (v : L.data.Form U p q) (a : R.data.Inside U) :
    (convertForm F G v).val (adapt G a) = v.val (adapt F a) :=
  (adapt G a).val.transform_self _

theorem convert_comp (H : R.data.Frame U) (v : L.data.Form U p q) :
    convertForm G H (convertForm F G v) = convertForm F H v := by
  apply Subtype.ext
  funext a
  rw [convert_read,convert_adapt,convert_read]

def frames (p q : ℕ) : L.data.Form U p q ≃ₗ[ℂ] N.data.Form U p q where
  toFun := convertForm F G
  invFun := convertForm G F
  left_inv v := (convert_comp F G F v).trans (convert_same F v)
  right_inv v := (convert_comp G F G v).trans (convert_same G v)
  map_add' u v := by
    apply Subtype.ext
    funext a
    exact map_add (a.val.transform (adapt G a).val le_rfl)
      (u.val (adapt F a)) (v.val (adapt F a))
  map_smul' z v := by
    apply Subtype.ext
    funext a
    exact map_smul (a.val.transform (adapt G a).val le_rfl) z (v.val (adapt F a))

abbrev inFrame (C : Chart X) (a : A.Admits C) : L.data.Inside U :=
  ⟨L.data.display C a F,inf_le_right⟩

theorem convert_in (v : L.data.Form U p q) (C : Chart X) (a : A.Admits C) :
    (convertForm F G v).val (inFrame G C a) = v.val (inFrame F C a) :=
  convert_adapt F G v (inFrame F C a)

def readForm (v : L.data.Form U p q) (C : Chart X) (a : A.Admits C) (x : X) :=
  Form.point v (inFrame F C a).val x 0

theorem convert_point (v : L.data.Form U p q) (C : Chart X) (a : A.Admits C)
    (hx : x ∈ C.e.source) (hu : x ∈ U) :
    readForm G (convertForm F G v) C a x = readForm F v C a x := by
  rw [readForm,readForm,Form.point_eq _ _ (inFrame G C a).property ⟨hx,hu⟩,
    Form.point_eq _ _ (inFrame F C a).property ⟨hx,hu⟩]
  exact congrArg (fun w => (inFrame G C a).val.atPoint x w 0) (convert_in F G v C a)

theorem closed_convert (v : L.data.Form U p q) (hv : L.data.dbar U p q v = 0) :
    N.data.dbar U p q (convertForm F G v) = 0 := by
  rw [convert_dbar,hv]
  exact (frames F G p (q+1)).map_zero

def holomorphic (v : L.data.Kernel U p) : N.data.Kernel U p :=
  ⟨convertForm F G v.val,closed_convert F G v.val v.property⟩

end ANNS.ChapterIII.Ohsawa
