module

public import ANNS.ChapterI.IntegralChainCohomologyMaps
public import ANNS.ChapterI.IntegralNonnegativeCohomologyExactness
public import Mathlib.Algebra.Homology.Homotopy

/-! # Actual chain homotopies induce equal arbitrary-coefficient cohomology maps

Positive degrees use the explicit transposed homotopy primitive. In
degree zero the vanishing chain differential proves equality of cochains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory HomologicalComplex

namespace ANNS.Integral.ChainCohomology
open ANNS.Integral.NonnegativeCohomology

universe u v
variable (F : Type v) [AddCommGroup F]
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ}

theorem chainHomotopy_component {φ ψ : K ⟶ L} (H : Homotopy φ ψ) (n : ℕ) (x : K.X n) :
    (φ.f n).hom x=(H.hom (n-1) n).hom ((K.d n (n-1)).hom x)+
      (L.d (n+1) n).hom ((H.hom n (n+1)).hom x)+(ψ.f n).hom x := by
  have h := H.comm n
  rw [dNext_nat,prevD_eq H.hom
    (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)] at h
  exact congrArg (fun k : K.X n ⟶ L.X n ↦ k.hom x) h

theorem dualCohomologyMap_homotopy {φ ψ : K ⟶ L} (H : Homotopy φ ψ) (n : ℕ)
    (x : ComplexCohomology L F n) : dualCohomologyMap F φ n x=dualCohomologyMap F ψ n x := by
  refine Quotient.inductionOn x ?_
  intro a
  have ha (y : L.X (n+1)) : a.val ((L.d (n+1) n).hom y)=0 :=
    LinearMap.congr_fun a.property y
  cases n with
  | zero =>
    apply congrArg (classOf (complexDifferential K F) (complexDifferential_square K F) 0)
    apply Subtype.ext
    ext y
    have h := congrArg a.val (chainHomotopy_component H 0 y)
    have hz : K.d 0 (0-1)=0 := K.shape _ _ (by decide)
    change a.val ((φ.f 0).hom y)=a.val ((ψ.f 0).hom y)
    simpa [hz,ha] using h
  | succ n =>
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨a.val.comp (H.hom n (n+1)).hom,?_⟩
    apply Subtype.ext
    ext y
    change a.val ((H.hom n (n+1)).hom ((K.d (n+1) n).hom y))=
      a.val ((φ.f (n+1)).hom y)-a.val ((ψ.f (n+1)).hom y)
    have h := congrArg a.val (chainHomotopy_component H (n+1) y)
    simp only [map_add,ha,add_zero] at h
    exact eq_sub_iff_add_eq.mpr h.symm

def dualCohomologyEquiv (e : HomotopyEquiv K L) (n : ℕ) :
    ComplexCohomology L F n ≃ₗ[ℤ] ComplexCohomology K F n where
  toLinearMap := dualCohomologyMap F e.hom n
  invFun := dualCohomologyMap F e.inv n
  left_inv x := by
    change dualCohomologyMap F e.inv n (dualCohomologyMap F e.hom n x)=x
    rw [← dualCohomologyMap_comp]
    exact (dualCohomologyMap_homotopy F e.homotopyInvHomId n x).trans (dualCohomologyMap_id F n x)
  right_inv x := by
    change dualCohomologyMap F e.hom n (dualCohomologyMap F e.inv n x)=x
    rw [← dualCohomologyMap_comp]
    exact (dualCohomologyMap_homotopy F e.homotopyHomInvId n x).trans (dualCohomologyMap_id F n x)

end ANNS.Integral.ChainCohomology
