module

public import ANNS.ChapterIII.CurveRealProduct
public import ANNS.ChapterIII.CurvePullClass

/-! # ANNS III.2, after (204). Pulling a product to a smooth model -/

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
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

namespace OnSubset
variable {Y : TopCat.{0}} {B : Atlas Y} {φ : Y ⟶ X} (h : B.Regular A φ)

def pull (l : List (Factor A)) : (line B).ClosedReal ⊤ (l.length*2) :=
  (line A).pullCycle (F:=φ) (line B) h ⊤ _ (productCycle l rfl)

def pullTwo (u : Factor A) : (line B).ClosedReal ⊤ 2 :=
  (line A).pullCycle (F:=φ) (line B) h ⊤ 2 (cycle u)

def forms (l : List (Factor A)) : ScalarForm B := (line B).asBase (pull h l).val

theorem forms_closed (l : List (Factor A)) : ClosedTest (forms h l) :=
  Pairing.closed_real _

theorem perm {l l' : List (Factor A)} (e : l.Perm l') : forms h l = forms h l' := by
  have hp : ∀ (l : List (Factor A)) (k : ℕ) (he : l.length = k), forms h l =
      (line B).asBase ((line A).pullCycle (F:=φ) (line B) h ⊤ _
        (productCycle l he)).val := by
    rintro _ _ rfl
    rfl
  rw [hp l _ e.length_eq,hp l' _ rfl]
  have eq : productCycle l e.length_eq = productCycle l' rfl :=
    Subtype.ext (Subtype.ext (congrArg BaseForm.val (product_perm e)))
  rw [eq]

theorem cons_at (u : Factor A) (l : List (Factor A))
    (a : (line A).Display) {x : X} (hx : x ∈ a.base) :
    realAt (productCycle (u::l) rfl).val a x =
      realAt (cycle u).val a x * realAt (productCycle l rfl).val a x := by
  rw [real_read _ _ le_top hx,real_read _ _ le_top hx,real_read _ _ le_top hx]
  exact wedge_eval _ _ _

theorem cons (u : Factor A) (l : List (Factor A)) :
    forms h (u::l) = Pairing.wedge ((line B).asBase (pullTwo h u).val) (forms h l) := by
  apply forms_ext
  intro a
  apply evaluate_ext
  intro z hz
  let y := a.e.symm z
  have hy : y ∈ a.base := a.from_domain hz
  obtain ⟨d,hd⟩ := (line A).displays_cover (φ y)
  have he (k : ℕ) (v : (line A).ClosedReal ⊤ k) :
      evaluate a.domain z (Pairing.read a ((line B).asBase
        ((line A).pullCycle (F:=φ) (line B) h ⊤ k v).val)) =
      Bidegree.back (Jacobian.hol (Display.along φ a d) (a.e y)) (realAt v.val d (φ y)) := by
    have hh := (real_read ((line A).pullCycle (F:=φ) (line B) h ⊤ k v).val a le_top hy).symm.trans
      (pullReal_at (F:=φ) (line A) (line B) h v.val a d hy hd trivial)
    dsimp only [y] at hh
    rw [a.e.right_inv hz.1] at hh
    dsimp only [y]
    rw [a.e.right_inv hz.1]
    exact hh
  change _ = evaluate a.domain z (Pairing.read a _ * Pairing.read a _)
  rw [wedge_eval]
  refine (he _ (productCycle (u::l) rfl)).trans ?_
  rw [cons_at u l d hd,map_mul]
  exact congrArg₂ (· * ·) (he _ (cycle u)).symm (he _ (productCycle l rfl)).symm

end OnSubset


end ANNS.ChapterIII.ComplexGeometry.CurveMass