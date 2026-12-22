module

public import ANNSUedaBridge.FormalModuleCone

/-! # ANNS IV.2.19. Universal property of the inverse limit in sheaves of modules -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

open CategoryTheory.Limits
namespace Powers

variable (T : Cone (system J M)) {W D : Opens J.base}
    (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)

theorem lift_add (a b : Coherence.Sec T.pt W) :
    liftValue T h hj hm (a + b) = liftValue T h hj hm a + liftValue T h hj hm b := by
  apply joint h hj hm
  intro n
  rw [map_add,lift_eq,lift_eq,lift_eq]
  exact map_add ((T.π.app (op n)).val.app (op W)).hom a b

theorem lift_smul (a : Model.Sec J W) (s : Coherence.Sec T.pt W) :
    liftValue T h hj hm (a • s) = a • liftValue T h hj hm s := by
  apply joint h hj hm
  intro n
  rw [map_smul,lift_eq,lift_eq]
  exact map_smul ((T.π.app (op n)).val.app (op W)).hom
    (show Coherence.Coeff (ComplexGeometry.structureSheaf (object J)) W from a) s

theorem lift_cut (i : D ≤ W) (s : Coherence.Sec T.pt W) :
    liftValue T h hj hm (Coherence.cut T.pt i s) =
      restrict J M (homOfLE i) (liftValue T h hj hm s) := by
  apply joint h hj hm
  intro n
  rw [lift_eq]
  have r := Oka.Transfer.action_res (T.π.app (op n)) i s
  refine r.trans ?_
  exact congrArg (restrict J (quotient J M n) (homOfLE i)) (lift_eq T h hj hm n s).symm

def liftCone (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) : T.pt ⟶ sheaf J M where
  val := {
    app U := ModuleCat.ofHom (X := T.pt.val.obj U) (Y := (sheaf J M).val.obj U)
      { toFun := liftValue T h hj hm (W:=U.unop)
        map_add' := lift_add T h hj hm
        map_smul' := lift_smul T h hj hm }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact lift_cut T h hj hm i.unop.le }

/-- The universal comparison is in the category of modules over the
completed structure sheaf, and uses the actual finite projection maps. -/
def isLimit (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) : IsLimit (cone J M) where
  lift S := liftCone S h hj hm
  fac S n := by
    apply SheafOfModules.hom_ext
    ext U s
    exact lift_eq S h hj hm n.unop (W:=U.unop) s
  uniq S f e := by
    apply SheafOfModules.hom_ext
    ext U s
    change (show Vectors J M U.unop from f.val.app U s) = liftValue S h hj hm (W:=U.unop) s
    apply joint h hj hm
    intro n
    rw [lift_eq]
    exact congrArg (fun k : S.pt ⟶ (system J M).obj (op n) => k.val.app U s) (e (op n))

end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
