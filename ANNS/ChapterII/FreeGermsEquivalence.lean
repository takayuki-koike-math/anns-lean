module

public import ANNS.ChapterII.FreeGermsSurjective

/-! # ANNS II.3.103, Stacks 01C6. Free trivializations are exactly the section families whose germs are bases, for any index set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


def data (e : M.over U ≅ localFree U I) : FrameGerms.Data M U I where
  v := StalkBasis.generator e le_rfl
  atPoint _ hx := StalkBasis.basis e hx
  agree _ hx := StalkBasis.basis_apply e hx

theorem data_ext {p q : FrameGerms.Data M U I} (h : ∀ i, p.v i = q.v i) : p = q := by
  cases p with
  | mk v a ha =>
    cases q with
    | mk w b hb =>
      have hw : v = w := funext h
      subst w
      have he : a = b := by
        funext x hx
        exact DFunLike.ext _ _ (fun i ↦ (ha x hx i).trans (hb x hx i).symm)
      subst b
      rfl

theorem generator (p : FrameGerms.Data M U I) (k : V ≤ U) (i : I) :
    StalkBasis.generator (localBasis p) k i = resM k (p.v i) :=
  (combine_gen p (Over.mk (homOfLE k)) i 1).trans (one_smul _ _)

theorem data_localBasis (p : FrameGerms.Data M U I) : data (localBasis p) = p :=
  data_ext (fun i ↦ (generator p le_rfl i).trans (Framing.resM_id _))

theorem col_data (e : M.over U ≅ localFree U I) (i : I) :
    col (data e) i = StalkBasis.column e i := by
  ext1
  ext1 V
  apply ConcreteCategory.hom_ext
  intro r
  change R X V.unop.left at r
  change r • resM V.unop.hom.le (StalkBasis.generator e le_rfl i) =
    StalkBasis.writeAt e V.unop.hom.le i r
  rw [← StalkBasis.generator_res e le_rfl V.unop.hom.le,StalkBasis.generator,← map_smul,
    smul_eq_mul,mul_one]

theorem localBasis_data (e : M.over U ≅ localFree U I) : localBasis (data e) = e := by
  suffices he : (localBasis (data e)).symm = e.symm from congrArg Iso.symm he
  apply Iso.ext
  change assemble (data e) = e.inv
  apply Sigma.hom_ext
  intro i
  exact (col_eq (data e) i).trans (col_data e i)

def equiv (M : Modules.Mod X) (U : Opens X) (I : Type u) :
    (M.over U ≅ localFree U I) ≃ FrameGerms.Data M U I where
  toFun := data
  invFun := FreeGerms.localBasis
  left_inv := localBasis_data
  right_inv := data_localBasis

end ANNS.ChapterII.Ringed.FreeGerms
