module

public import Oka.HyperFiveTerms

/-! The five-term sequence uses the actual d₂ from (0,1) to (2,0). Only two exterior terms have to vanish. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 117000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {E : E₂CohomologicalSpectralSequence D} {A B : D}
variable (c : Convergence E 0 1 A) (b : Convergence E 0 2 B)

def startIso {n : ℤ} (a : Convergence E 0 n A) : a.obj 1 ≅ a.gr 0 :=
  let _ : IsIso (a.out 0) := (a.exact 0).isIso_g_iff.mpr (a.zero 0 le_rfl)
  asIso (a.out 0)

def firstGr : (E.page 2).X (1,0) ≅ c.obj 1 :=
  c.stable 2 0 le_rfl (by decide) (by decide) ≪≫ (startIso c).symm

def kernelGr (l : IsZero ((E.page 2).X (-2,2))) :
    c.gr 1 ≅ kernel (outgoing E 2 le_rfl 0 1) :=
  (c.stable 3 1 (by decide) (by decide) (by decide)).symm ≪≫
    nextKernel E 2 le_rfl 0 1 (l.eq_of_src _ _)

def cokernelGr (h : IsZero ((E.page 2).X (4,-1))) :
    b.obj 1 ≅ cokernel (outgoing E 2 le_rfl 0 1) :=
  startIso b ≪≫ (b.stable 3 0 (by decide) (by decide) (by decide)).symm ≪≫
    nextCokernel E 2 le_rfl 2 0 (h.eq_of_tgt _ _)

def five (l : IsZero ((E.page 2).X (-2,2)))
    (h : IsZero ((E.page 2).X (4,-1))) :
    FiveTerms ((E.page 2).X (1,0)) A ((E.page 2).X (0,1)) ((E.page 2).X (2,0)) B
      (outgoing E 2 le_rfl 0 1) := by
  let _ := b.mono 1
  exact FiveTerms.splice _ _ (c.exact 1) (firstGr c) c.terminal.symm (kernelGr c l)
    ((cokernelGr b h).inv ≫ b.emb 1)
end Oka.Grauert.Hyper.Pages
