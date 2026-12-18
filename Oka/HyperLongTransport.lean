module

public import Oka.HyperLongSequence

/-! Objectwise transport of a long exact sequence and the low-degree five terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 131000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {U B V : ℕ → D} {δ : ∀ p, V p ⟶ U (p+1)}
variable {U' B' V' : ℕ → D} (c : LongSequence U B V δ)

namespace LongSequence

def transport (a : ∀ p, U p ≅ U' p) (b : ∀ p, B p ≅ B' p) (e : ∀ p, V p ≅ V' p) :
    LongSequence U' B' V' (fun p => (e p).inv ≫ δ p ≫ (a (p+1)).hom) where
  first p := (a p).inv ≫ c.first p ≫ (b p).hom
  second p := (b p).inv ≫ c.second p ≫ (e p).hom
  mono := by let _ := c.mono; infer_instance
  exact p := by
    apply exact_four
    · exact transport_pair _ ((c.exact p).exact 0) (a p).inv (b p).symm (e p).hom
    · exact transport_pair _ ((c.exact p).exact 1) (b p).inv (e p).symm (a (p+1)).hom
    · exact transport_pair _ ((c.exact p).exact 2) (e p).inv (a (p+1)).symm (b (p+1)).hom

def initial : FiveTerms (U 0) (B 0) (V 0) (U 1) (B 1) (δ 0) :=
  ⟨c.first 0,c.second 0,c.first 1,c.mono,c.exact 0⟩

def short (p : ℕ) (l : p = 0 ∨ ∀ q, q+1 = p → δ q = 0) (r : δ p = 0) :
    ShortRow (U p) (B p) (V p) := by
  refine ShortRow.ofExact _ (ShortComplex.ShortExact.mk' ((c.exact p).exact 0) ?_ ?_)
  · cases p with
    | zero => exact c.mono
    | succ q =>
      have h : δ q = 0 := (l.resolve_left (by omega)) q rfl
      exact (((c.exact q).sc 2).exact_iff_mono h).mp ((c.exact q).exact 2)
  · exact (((c.exact p).sc 1).exact_iff_epi r).mp ((c.exact p).exact 1)
end LongSequence
end Oka.Grauert.Hyper
