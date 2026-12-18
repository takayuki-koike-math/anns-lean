module

public import Oka.HyperPageMaps

/-! Local stationarity at any bidegree, degeneration of the whole sequence, and the associated graded. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 117000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (E : E₂CohomologicalSpectralSequence D)
variable (s p q : ℤ)

def StopsAt : Prop :=
  ∀ (r : ℤ) (hr : 2 ≤ r), s ≤ r → incoming E r hr p q = 0 ∧ outgoing E r hr p q = 0

def Degenerates : Prop := ∀ i j : ℤ, StopsAt E s i j

def onestep (r : ℤ) (hr : 2 ≤ r)
    (l : incoming E r hr p q = 0) (h : outgoing E r hr p q = 0) :
    (E.page (r+1) (by omega)).X (p,q) ≅ (E.page r hr).X (p,q) :=
  nextKernel E r hr p q l ≪≫ (by rw [h]; exact kernelZeroIsoSource)

def since (hs : 2 ≤ s) (h : StopsAt E s p q) (r : ℤ) (u : s ≤ r) :
    (E.page r (by omega)).X (p,q) ≅ (E.page s hs).X (p,q) := by
  induction r using Int.inductionOn' (b := s) with
  | zero => exact Iso.refl _
  | succ r l ih =>
    have e := h r (hs.trans l) l
    exact onestep E p q r (hs.trans l) e.1 e.2 ≪≫ ih l
  | pred r l _ => omega

variable {E s} {a n : ℤ} {A : D} (c : Convergence E a n A)

def graded (hs : 2 ≤ s) (h : StopsAt E s (n-q) q) :
    (E.page s hs).X (n-q,q) ≅ c.gr q :=
  let r := max s (max (q-a+2) (n-q+1))
  (since E s (n-q) q hs h r (by omega)).symm ≪≫
    c.stable r q (by omega) (by omega) (by omega)

def graded₂ (h : Degenerates E 2) :
    (E.page 2).X (n-q,q) ≅ c.gr q :=
  graded q c le_rfl (h _ _)
end Oka.Grauert.Hyper.Pages
