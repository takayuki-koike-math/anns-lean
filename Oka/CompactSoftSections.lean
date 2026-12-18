module

public import Oka.CompactSoftTopology

/-! Softness tested by extension of sections from neighbourhoods of compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactSoft
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X] {U V W : Opens X} {K L Z : Set X}
variable {F G : AbSheaf X} {S : ShortComplex (AbSheaf X)}

def Soft (F : AbSheaf X) : Prop :=
  ∀ ⦃U : Opens X⦄ (s : ASec F U) ⦃K : Set X⦄, IsCompact K → K ⊆ U →
    ∃ t : ASec F ⊤, ∃ V : Opens X, K ⊆ V ∧ ∃ i : V ≤ U,
      rr F le_top t = rr F i s

theorem flasque (h : TopCat.Sheaf.IsFlasque F) : Soft F := by
  intro U s K _ i
  obtain ⟨t,e⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
    (h.epi (homOfLE (show U ≤ ⊤ from le_top)).op) s
  exact ⟨t,U,i,le_rfl,e.trans (rr_id F s).symm⟩

def Lifts (S : ShortComplex (AbSheaf X)) (s : ASec S.X₃ U) (K : Set X) :=
  ∃ V : Opens X, K ⊆ V ∧ ∃ j : V ≤ U, ∃ t : ASec S.X₂ V, aa S.g V t = rr S.X₃ j s

theorem empty (s : ASec S.X₃ U) : Lifts S s ∅ := by
  refine ⟨⊥,empty_subset _,bot_le,0,?_⟩
  exact rr_eq S.X₃ (fun _ : Empty => ⊥) (fun _ => bot_le)
    (by intro x hx; exact False.elim hx) _ _ (by intro e; cases e)
end Oka.Grauert.CompactSoft
