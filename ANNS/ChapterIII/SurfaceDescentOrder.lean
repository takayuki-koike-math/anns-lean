module

public import ANNS.ChapterIII.InitialResolutionResult

/-! # ANNS III.2.71–72. A strict colength drop from lifting elements modulo the weak transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {n m k : ℕ}
    {Q : Ideal A} {J : Ideal B}

/-- A strict embedding missing the top leaves room for one further step. -/
theorem dim_succ {X Y : Type} [PartialOrder X] [PartialOrder Y] [OrderTop Y] [Nonempty X]
    (f : X → Y) (h : StrictMono f) (h' : ∀ x, f x < ⊤) :
    Order.krullDim X + 1 ≤ Order.krullDim Y := by
  let g : WithBot Xᵒᵈ → Yᵒᵈ :=
    WithBot.recBotCoe (OrderDual.toDual ⊤) (fun x => OrderDual.toDual (f (OrderDual.ofDual x)))
  have hg : StrictMono g := by
    intro x y e
    cases x using WithBot.recBotCoe with
    | bot =>
      cases y using WithBot.recBotCoe with
      | bot => exact False.elim ((lt_irrefl _) e)
      | coe y => exact h' (OrderDual.ofDual y)
    | coe x =>
      cases y using WithBot.recBotCoe with
      | bot => exact False.elim (not_lt_bot e)
      | coe y =>
        have e₁ : x < y := WithBot.coe_lt_coe.mp e
        exact h (show OrderDual.ofDual y < OrderDual.ofDual x from e₁)
  have k := Order.krullDim_le_of_strictMono g hg
  rwa [Order.krullDim_withBot,Order.krullDim_orderDual,Order.krullDim_orderDual] at k

theorem drop_of_strict (f : Set.Ici J → Set.Ici Q) (h : StrictMono f)
    (h' : ∀ x, f x < ⊤) : Order.coheight J + 1 ≤ Order.coheight Q := by
  rw [← WithBot.coe_le_coe,WithBot.coe_add,WithBot.coe_one,
    Order.coheight_eq_krullDim_Ici,Order.coheight_eq_krullDim_Ici]
  exact dim_succ f h h'

theorem quotient_length (Q : Ideal A) :
    Module.length A (A ⧸ Q) = Order.coheight Q := Module.length_quotient

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
