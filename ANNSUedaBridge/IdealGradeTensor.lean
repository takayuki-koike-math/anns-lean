module

public import ANNSUedaBridge.IdealGradeCartier

/-!
# ANNS IV.2.6, the graded pieces of a locally principal regular ideal

The tensor power uses the module tensor product on the zeroth jet.
The isomorphism is obtained by classification of invertible modules.
-/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.SteinLimit.IdealGrade

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change
open JetStage FormalSpace.Completed
open FormalModules Cartier Cartier.Twist Descent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option Elab.async false

section Tensor

variable {X : RingedSpace.{0}} {M : Modules.Mod X}

/-- Tensor power of a module sheaf, with the structure sheaf in degree zero. -/
def tensorPower (M : Modules.Mod X) : ℕ → Modules.Mod X :=
  Nat.rec (motive := fun _ => Modules.Mod X) (SheafOfModules.unit (Modules.ring X))
    (fun _ P => (Modules.tensor M).obj P)

theorem tensorInvertible (h : Modules.Invertible M) (n : ℕ) :
    Modules.Invertible (tensorPower M n) := by
  induction n with
  | zero => exact Descent.unit_invertible X
  | succ n ih => exact Framing.invertible_tensor ih h

theorem tensorClass (h : Modules.Invertible M) (n : ℕ) :
    lineClass _ (tensorInvertible h n) = n • lineClass _ h := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact Descent.unit_class X
  | succ n ih =>
    rw [succ_nsmul,← ih]
    exact Framing.remark_3_104_tensor (tensorInvertible h n) h

end Tensor

variable {A : ANM}

/-- An invertible defining ideal yields invertible pieces on the zeroth jet. -/
theorem degreeInvertible (h : Modules.Invertible A.I.asModule) (n : ℕ) :
    Modules.Invertible (degree A n) :=
  FramePullback.invertible (thick A.I 0).ambient (powerInvertible h n)

/-- Restrict the class of the ideal before multiplying by the degree. -/
theorem degreeClass (h : Modules.Invertible A.I.asModule) (n : ℕ) :
    lineClass _ (degreeInvertible (A := A) h n) =
      n • Intersection.restrictLine (A.jetIn 0) (lineClass _ h) := by
  refine (Intersection.restrict_apply (A.jetIn 0) (powerInvertible h n)).symm.trans ?_
  rw [powerClass h,map_nsmul]

theorem conormalClass (h : Modules.Invertible A.I.asModule) :
    lineClass _ (degreeInvertible (A := A) h 1) =
      Intersection.restrictLine (A.jetIn 0) (lineClass _ h) := by
  rw [degreeClass,one_smul]

/-- Existence of a module isomorphism for every degree, including degree zero. -/
theorem degreeTensor (h : Modules.Invertible A.I.asModule) (n : ℕ) :
    Nonempty (degree A n ≅ tensorPower (normalDual A) n) := by
  apply (class_eq_iff (degreeInvertible (A := A) h n)
    (tensorInvertible (degreeInvertible (A := A) h 1) n)).mp
  rw [tensorClass (degreeInvertible (A := A) h 1),degreeClass h,conormalClass h]

end ANNS.ChapterIV.SteinLimit.IdealGrade
