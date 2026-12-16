module

public import ANNS.ChapterII.BundleSheafLiftMatrix

/-! # ANNS II.3.108. The matrix with columns equal to the images of a finite list of sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

variable {I : Type} [Fintype I]

namespace Compatible
variable {b : Family V W} (hb : Compatible P Q b)
    (e : BasisChart Q U I)

def columns (h : T ≤ U) (r : I → sec P.sheaf T) : Matrix I I (B.ring T) :=
  Matrix.of fun i j ↦ e.readMap h (hb.onSections T (r j)) i

theorem columns_res (h : T ≤ U) (k : D ≤ T) (r : I → sec P.sheaf T) :
    hb.columns e (k.trans h) (fun j ↦ resM k (r j)) =
      (B.restrict (homOfLE k)).mapMatrix (hb.columns e h r) := by
  ext i j x
  exact congrArg (fun v ↦ e.read x.val v i) (BasisChart.natural hb.map k (r j) x)

theorem columns_identity (h : T ≤ U) (r : I → sec P.sheaf T) (x : T)
    (hr : ∀ j, b x.val (P.ev (r j) x) = Q.ev (e.basis h j) x) :
    (value B x).mapMatrix (hb.columns e h r) = 1 := by
  ext i j
  change e.read x.val (Q.ev (hb.onSections T (r j)) x) i = _
  rw [hb.onSections_apply,hr]
  change (e.readMap h (e.basis h j) i).val x = _
  rw [e.read_basis,Matrix.one_apply]
  split <;> rfl

theorem columns_mulVec (h : T ≤ U) (r : I → sec P.sheaf T) (c : I → B.ring T) :
    (hb.columns e h r).mulVec c =
      e.readMap h (hb.onSections T (∑ i, c i • r i)) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,columns,Matrix.of_apply,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem surjective_of_columns (h : T ≤ U) (r : I → sec P.sheaf T)
    (hm : Function.Surjective (hb.columns e h r).mulVec) :
    Function.Surjective (hb.onSections T) := by
  intro s
  obtain ⟨v,hv⟩ := hm (e.readMap h s)
  exact ⟨_,e.read_injective h ((hb.columns_mulVec e h r v).symm.trans hv)⟩

end Compatible

end ANNS.ChapterII.Ringed.BundleSections
