module

public import Oka.HyperSpectralPropagation

/-! A page term with no incoming differential has next term the kernel. With no outgoing differential it has next term the cokernel. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 127000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (E : E₂CohomologicalSpectralSequence D)

def kernelHomology (S : ShortComplex D) (h : S.f = 0) :
    S.homology ≅ kernel S.g :=
  let _ := S.isIso_homologyπ h
  (asIso S.homologyπ).symm ≪≫ S.cyclesIsoKernel

def cokernelHomology (S : ShortComplex D) (h : S.g = 0) :
    S.homology ≅ cokernel S.f :=
  let _ := S.isIso_homologyι h
  asIso S.homologyι ≪≫ S.opcyclesIsoCokernel

variable (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)

abbrev incoming :=
  (E.page r hr).d (p-r,q+r-1) (p,q)

abbrev outgoing :=
  (E.page r hr).d (p,q) (p+r,q+1-r)

abbrev around :=
  (E.page r hr).sc' (p-r,q+r-1) (p,q) (p+r,q+1-r)

def nextHomology :
    (E.page (r+1) (by omega)).X (p,q) ≅ (around E r hr p q).homology :=
  (E.iso r (r+1) (p,q) rfl hr).symm ≪≫
    (E.page r hr).homologyIsoSc' _ _ _
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.up'_Rel]; ext <;> simp))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up'_Rel]; ext <;> simp; omega))

def nextKernel (h : incoming E r hr p q = 0) :
    (E.page (r+1) (by omega)).X (p,q) ≅ kernel (outgoing E r hr p q) :=
  nextHomology E r hr p q ≪≫ kernelHomology _ h

def nextCokernel (h : outgoing E r hr p q = 0) :
    (E.page (r+1) (by omega)).X (p,q) ≅ cokernel (incoming E r hr p q) :=
  nextHomology E r hr p q ≪≫ cokernelHomology _ h
end Oka.Grauert.Hyper.Pages
