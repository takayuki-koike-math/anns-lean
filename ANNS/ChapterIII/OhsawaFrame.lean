module

public import ANNS.ChapterIII.OhsawaPreparation

/-! # ANNS III.2.194. Transporting (p,q)-forms between holomorphic line frames on the same open set. -/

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

/-- Preserve the coordinate domain and put the given holomorphic frame over it. -/
abbrev adapt (D : N.data.Inside U) : L.data.Inside U :=
  ⟨⟨D.val.chart,D.val.admitted,U,F,D.val.base,D.val.source,D.property⟩,D.property⟩

theorem adapt_change (a d : R.data.Inside U) (i : a.val.base ≤ d.val.base)
    (v : Column d.val.domain 1) :
    (adapt F a).val.transform (adapt F d).val i v =
      (adapt G a).val.transform (adapt G d).val i v := by
  apply a.val.ext
  intro x hx j
  change (adapt F a).val.atPoint x _ j = (adapt G a).val.atPoint x _ j
  rw [(adapt F a).val.at_transform (adapt F d).val i v j hx,
    (adapt G a).val.at_transform (adapt G d).val i v j hx]
  have hh : x ∈ U := a.property hx
  change (∑ l, F.read x (F.write x (Pi.single l 1)) j •
    Bidegree.back (Jacobian.hol (a.val.coords d.val) (a.val.e x)) (d.val.atPoint x v l)) =
    (∑ l, G.read x (G.write x (Pi.single l 1)) j •
    Bidegree.back (Jacobian.hol (a.val.coords d.val) (a.val.e x)) (d.val.atPoint x v l))
  simp only [F.read_write hh,G.read_write hh]

def changed (v : L.data.Form U p q) : N.data.Columns U :=
  fun a => a.val.transform (adapt G a).val le_rfl (v.val (adapt F a))

theorem matching (v : L.data.Form U p q) : N.data.Matching (changed F G v) := by
  intro a d ha hd i
  let u : N.data.Inside U := ⟨a,ha⟩
  let t : N.data.Inside U := ⟨d,hd⟩
  have l : v.val (adapt F u) =
      (adapt G u).val.transform (adapt G t).val i (v.val (adapt F t)) :=
    (Form.change v (adapt F u).val (adapt F t).val ha hd i).trans
      (adapt_change F G u t i _)
  change a.transform (adapt G u).val le_rfl (v.val (adapt F u)) =
    a.transform d i (d.transform (adapt G t).val le_rfl (v.val (adapt F t)))
  rw [l,Display.transform_comp,Display.transform_comp]

def convertForm (v : L.data.Form U p q) : N.data.Form U p q :=
  ⟨changed F G v,matching F G v,fun a ha =>
    a.transform_degree (adapt G ⟨a,ha⟩).val le_rfl
      (Form.degree v (adapt F ⟨a,ha⟩).val ha)⟩

theorem convert_read (v : L.data.Form U p q) (a : N.data.Inside U) :
    (convertForm F G v).val a = a.val.transform (adapt G a).val le_rfl (v.val (adapt F a)) := rfl

theorem convert_dbar (v : L.data.Form U p q) :
    N.data.dbar U p q (convertForm F G v) = convertForm F G (L.data.dbar U p q v) := by
  apply Subtype.ext
  funext a
  exact a.val.transform_anti (adapt G a).val le_rfl (v.val (adapt F a))

end ANNS.ChapterIII.Ohsawa

