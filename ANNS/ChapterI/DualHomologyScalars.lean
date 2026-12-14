module

public import ANNS.ChapterI.DualHomologyInjective

/-! # Coefficient scalars on actual dual-cohomology quotients

Scalar multiplication is postcomposition on the coefficient module,
descended through the actual boundary subgroup. The evaluation isomorphism
for injective coefficients is linear over these coefficient scalars.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.DualHomology

variable {R S A B C M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
    [Module S M] [SMulCommClass R S M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f=0)

def coefficientScalar (s : S) : M →ₗ[R] M where
  toFun x := s • x
  map_add' := smul_add s
  map_smul' r x := (smul_comm r s x).symm

scoped instance coefficientSMul : SMul S (Dual (M := M) f g hfg) :=
  ⟨fun s x ↦ coefficientMap f g hfg (coefficientScalar s) x⟩

theorem coefficient_smul_mk (s : S) (u : (precomp (M := M) f).ker) :
    s • (Submodule.Quotient.mk u : Dual (M := M) f g hfg)=
      Submodule.Quotient.mk (mapDualCycles f (coefficientScalar s) u) := rfl

scoped instance coefficientModule : Module S (Dual (M := M) f g hfg) where
  smul := fun s x ↦ coefficientMap f g hfg (coefficientScalar s) x
  one_smul x := by
    refine Quotient.inductionOn x (fun u ↦ ?_)
    change Submodule.Quotient.mk (mapDualCycles f (coefficientScalar (1 : S)) u)=Submodule.Quotient.mk u
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    exact one_smul S (u.val b)
  mul_smul s t x := by
    refine Quotient.inductionOn x (fun u ↦ ?_)
    change Submodule.Quotient.mk (mapDualCycles f (coefficientScalar (s*t)) u)=
      Submodule.Quotient.mk (mapDualCycles f (coefficientScalar s) (mapDualCycles f (coefficientScalar t) u))
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    exact mul_smul s t (u.val b)
  smul_zero s := (coefficientMap f g hfg (coefficientScalar s)).map_zero
  smul_add s x y := (coefficientMap f g hfg (coefficientScalar s)).map_add x y
  add_smul s t x := by
    refine Quotient.inductionOn x (fun u ↦ ?_)
    change Submodule.Quotient.mk (mapDualCycles f (coefficientScalar (s+t)) u)=
      Submodule.Quotient.mk (mapDualCycles f (coefficientScalar s) u)+
        Submodule.Quotient.mk (mapDualCycles f (coefficientScalar t) u)
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    exact add_smul s t (u.val b)
  zero_smul x := by
    refine Quotient.inductionOn x (fun u ↦ ?_)
    change Submodule.Quotient.mk (mapDualCycles f (coefficientScalar (0 : S)) u)=Submodule.Quotient.mk 0
    congr 1
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    exact zero_smul S (u.val b)

theorem iota_coefficient_smul (s : S) (x : Dual (M := M) f g hfg) :
    iota f g hfg (s • x)=s • iota f g hfg x := by
  exact iota_natural f g hfg (coefficientScalar s) x

def coefficientIota : Dual (M := M) f g hfg →ₗ[S] (Homology f g hfg →ₗ[R] M) where
  toFun := iota f g hfg
  map_add' := (iota f g hfg).map_add
  map_smul' := iota_coefficient_smul f g hfg

def coefficientEquivOfBaer (hM : Module.Baer R M) :
    Dual (M := M) f g hfg ≃ₗ[S] (Homology f g hfg →ₗ[R] M) :=
  LinearEquiv.ofBijective (coefficientIota f g hfg)
    ⟨iota_injective_of_baer f g hfg hM,iota_surjective_of_baer f g hfg hM⟩

end ANNS.DualHomology
