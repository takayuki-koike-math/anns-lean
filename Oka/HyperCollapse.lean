module

public import Oka.HyperIsolate

/-! Objectwise computation when the cohomology objects are acyclic in positive degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]

theorem collapse (M : DerivedCategory.Plus C) (n : ℤ)
    (t : ∀ i : ℤ, i < n → ∀ q : ℕ, IsZero ((F.rightDerived (q+1)).obj (coh M i))) :
    Nonempty ((derivedH F n).obj M ≅ (F.rightDerived 0).obj (coh M n)) := by
  have b (i k : ℤ) (a : i < n) (c : n ≤ k) (_ : k ≤ n+1) :
      IsZero ((F.rightDerived (k-i).toNat).obj (coh M i)) := by
    have e : (k-i).toNat = (k-i-1).toNat+1 := by omega
    rw [e]
    exact t i a _
  have v := isolate F M n n le_rfl b (fun _ _ _ _ _ _ => by omega)
  rw [sub_self,Int.toNat_zero] at v
  exact v

theorem collapse_via (e : F.rightDerived 0 ≅ F) (M : DerivedCategory.Plus C) (n : ℤ)
    (t : ∀ i : ℤ, i < n → ∀ q : ℕ, IsZero ((F.rightDerived (q+1)).obj (coh M i))) :
    Nonempty ((derivedH F n).obj M ≅ F.obj (coh M n)) := by
  obtain ⟨a⟩ := collapse F M n t
  exact ⟨a ≪≫ e.app _⟩
end Oka.Grauert.Hyper
