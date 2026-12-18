module

public import Oka.HyperRowQuotient

/-! Comparison of two exact pairs ending in epimorphisms. An isomorphism on the first two terms induces an isomorphism on the last. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
open ComposableArrows
variable {A B M A' B' M' : C}
variable {f : A ⟶ B} {g : B ⟶ M} {f' : A' ⟶ B'} {g' : B' ⟶ M'}
variable (s : (mk₂ f g).Exact) (t : (mk₂ f' g').Exact)
variable [Epi g] [Epi g']

def onQuotient (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f') :
    M ⟶ M' :=
  have h : (ShortComplex.mk f g (consecutive_zero s)).Exact := s.exact 0
  h.desc (b ≫ g') (by change f ≫ b ≫ g' = 0; rw [← assoc,w,assoc,consecutive_zero t, comp_zero])

omit [Epi g'] in
@[reassoc]
theorem onQuotient_eq (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f') :
    g ≫ onQuotient s t a b w = b ≫ g' := by
  have h : (ShortComplex.mk f g (consecutive_zero s)).Exact := s.exact 0
  exact h.g_desc (b ≫ g') (by change f ≫ b ≫ g' = 0; rw [← assoc,w,assoc,consecutive_zero t, comp_zero])

variable (a : A ≅ A') (b : B ≅ B') (w : f ≫ b.hom = a.hom ≫ f')

def quotientIso : M ≅ M' where
  hom := onQuotient s t a.hom b.hom w
  inv := onQuotient t s a.inv b.inv (by
    rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ← assoc,← w,assoc,
      Iso.hom_inv_id,comp_id])
  hom_inv_id := by
    rw [← cancel_epi g,onQuotient_eq_assoc,onQuotient_eq,Iso.hom_inv_id_assoc,comp_id]
  inv_hom_id := by
    rw [← cancel_epi g',onQuotient_eq_assoc,onQuotient_eq,Iso.inv_hom_id_assoc,comp_id]

@[reassoc]
theorem quotientIso_hom :
    g ≫ (quotientIso s t a b w).hom = b.hom ≫ g' :=
  onQuotient_eq s t _ _ w
end Oka.Grauert.Hyper.Exchange
