module

public import Oka.ComplexStalkExact

/-! The quotient and the kernel of the actual linear map on stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ComplexStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I : Type}
variable (c : ℂ →+* Coeff S ⊤) {M N F : SheafOfModules.{0} S}


variable (p : Y) (a : M ⟶ N)

theorem range :
    LinearMap.range (morph c p a) = LinearMap.ker (morph c p (cokernel.π a)) :=
  (exact c p (ShortComplex.exact_cokernel a)).linearMap_ker_eq.symm

theorem ker :
    LinearMap.range (morph c p (kernel.ι a)) = LinearMap.ker (morph c p a) :=
  (exact c p (ShortComplex.exact_kernel a)).linearMap_ker_eq.symm

def quotientEquiv :
    (G c N p ⧸ (morph c p a).range) ≃ₗ[ℂ] G c (cokernel a) p :=
  (Submodule.quotEquivOfEq _ _ (range c p a)).trans
    ((morph c p (cokernel.π a)).quotKerEquivOfSurjective (onto c _ _))

theorem quotientEquiv_mk (x : G c N p) :
    quotientEquiv c p a (Submodule.Quotient.mk x) = morph c p (cokernel.π a) x := by
  rw [quotientEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

def kernelEquiv :
    G c (kernel a) p ≃ₗ[ℂ] (morph c p a).ker :=
  (LinearEquiv.ofInjective _ (injective c (kernel.ι a) p)).trans
    (LinearEquiv.ofEq _ _ (ker c p a))

theorem kernelEquiv_val (x : G c (kernel a) p) :
    (kernelEquiv c p a x).val = morph c p (kernel.ι a) x := rfl

open Serre

def quotientSections (h : PointSupported p (cokernel a)) :
    let _ := sectionsModule c (cokernel a)
    (G c N p ⧸ (morph c p a).range) ≃ₗ[ℂ] Sec (cokernel a) ⊤ :=
  let _ := sectionsModule c (cokernel a)
  (quotientEquiv c p a).trans (sectionsEquiv c h).symm

def kernelSections (h : PointSupported p (kernel a)) :
    let _ := sectionsModule c (kernel a)
    Sec (kernel a) ⊤ ≃ₗ[ℂ] (morph c p a).ker :=
  let _ := sectionsModule c (kernel a)
  (sectionsEquiv c h).trans (kernelEquiv c p a)

end Oka.Grauert.ComplexStalk
