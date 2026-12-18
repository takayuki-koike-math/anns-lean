module

public import Oka.HyperBoundaryNatural
public import Oka.HyperPlacedDerived
public import Oka.HyperTriangleSequence
public import Oka.HyperRowQuotient

/-! The connection and the two adjacent exact pairs for single objects in degree zero, including the acyclic dimension shift. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 122000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
open ComposableArrows
variable {S T : ShortComplex C} (s : S.ShortExact) (t : T.ShortExact) (q : ℕ)

def placedδ :
    (onPlaced F q).obj S.X₃ ⟶ (onPlaced F (↑(q+1 : ℕ))).obj S.X₁ :=
  derivedLink F (delta _ (place_exact 0 s)) _ _ (by omega)

@[reassoc]
theorem placedδ_natural (u : S ⟶ T) :
    placedδ F s q ≫ (onPlaced F (↑(q+1 : ℕ))).map u.τ₁ =
      (onPlaced F q).map u.τ₃ ≫ placedδ F t q := by
  unfold placedδ
  erw [← derivedLink_post F _ _ _ _ (Plus.Q.map ((place C 0).map u.τ₁)),
    delta_natural (place_exact 0 s) (place_exact 0 t) ((place C 0).mapShortComplex.map u),
    derivedLink_pre]
  rfl

theorem placed_last :
    (mk₂ ((onPlaced F q).map S.g) (placedδ F s q)).Exact :=
  (long_exact F _ (place_exact 0 s)).right q (↑(q+1 : ℕ)) (by omega)

theorem placed_first :
    (mk₂ (placedδ F s q) ((onPlaced F (↑(q+1 : ℕ))).map S.f)).Exact :=
  (long_exact F _ (place_exact 0 s)).left q (↑(q+1 : ℕ)) (by omega)

theorem placed_epi (h : IsZero ((F.rightDerived (q+1)).obj S.X₂)) :
    Epi (placedδ F s q) := by
  have v := IsZero.of_iso h (onPlacedIso F S.X₂ (q+1))
  have e : (ShortComplex.mk _ _ (consecutive_zero (placed_first F s q))).Exact :=
    (placed_first F s q).exact 0
  exact e.epi_f (v.eq_of_tgt _ _)
end Oka.Grauert.Hyper.Exchange
