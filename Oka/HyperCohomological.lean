module

public import Oka.HyperStable
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! The full bounded-below subcategory defined by cohomology in an extension-, kernel- and cokernel-closed class. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
open ZeroObject
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {P : C → Prop} (s : Stable P)

def onCohomology (P : C → Prop) : ObjectProperty (DerivedCategory.Plus C) :=
  fun K => ∀ n, P (coh K n)

theorem zero_iff (K : DerivedCategory.Plus C) : IsZero K ↔ ∀ n, IsZero (coh K n) := by
  refine ⟨fun e n => (DerivedCategory.Plus.homologyFunctor C n).map_isZero e,?_⟩
  intro h
  have i : IsIso (0 : K ⟶ K) :=
    (DerivedCategory.Plus.isIso_iff _).mpr (fun n => (h n).isIso (h n) _)
  exact (IsZero.iff_id_eq_zero _).mpr
    (by rw [← IsIso.hom_inv_id (0 : K ⟶ K),zero_comp])

def shiftCoh (K : DerivedCategory.Plus C) (r n : ℤ) :
    coh (K⟦r⟧) n ≅ coh K (r+n) :=
  ((DerivedCategory.Plus.homologyFunctor C 0).shiftIso r n (r+n) rfl).app K

include s

theorem Stable.isoClosed : (onCohomology P).IsClosedUnderIsomorphisms where
  of_iso e h := fun n => s.of_iso
    ((DerivedCategory.Plus.homologyFunctor C n).mapIso e.symm) (h n)

theorem Stable.shiftClosed : (onCohomology P).IsStableUnderShift ℤ where
  isStableUnderShiftBy r := ⟨fun K h n => s.of_iso (shiftCoh K r n) (h (r+n))⟩

theorem Stable.containsZero : (onCohomology P).ContainsZero :=
  ⟨⟨0,isZero_zero _,fun n => s.zero ((zero_iff _).mp (isZero_zero _) n)⟩⟩
end Oka.Grauert.Hyper
