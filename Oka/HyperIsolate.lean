module

public import Oka.HyperAcyclic

/-! Isolating one cohomology sheaf in the derived image by four half-diagonal vanishings. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]

theorem first_diagonal (M : DerivedCategory.Plus C) (r n : ℤ) (e : r ≤ n) [M.IsGE r]
    (u : ∀ i k : ℤ, r < i → i ≤ k → n-1 ≤ k → k ≤ n →
      IsZero ((F.rightDerived (k-i).toNat).obj (coh M i))) :
    Nonempty ((derivedH F n).obj M ≅ (F.rightDerived (n-r).toNat).obj (coh M r)) := by
  let _ := left_edge F _ (distinguished M r) n
    (vanish_high F M r (n-1) (fun i a b => u i (n-1) a b le_rfl (by omega)))
    (vanish_high F M r n (fun i a b => u i n a b (by omega) le_rfl))
  obtain ⟨v⟩ := layer M r
  exact ⟨(asIso ((derivedH F n).map (cut M r).mor₁)).symm ≪≫
    (derivedH F n).mapIso v ≪≫ singleNonnegative F _ r n e⟩

theorem isolate (M : DerivedCategory.Plus C) (r n : ℤ) (e : r ≤ n)
    (t : ∀ i k : ℤ, i < r → n ≤ k → k ≤ n+1 →
      IsZero ((F.rightDerived (k-i).toNat).obj (coh M i)))
    (u : ∀ i k : ℤ, r < i → i ≤ k → n-1 ≤ k → k ≤ n →
      IsZero ((F.rightDerived (k-i).toNat).obj (coh M i))) :
    Nonempty ((derivedH F n).obj M ≅ (F.rightDerived (n-r).toNat).obj (coh M r)) := by
  let _ := right_edge F _ (distinguished M (r-1)) n
    (vanish_low F M _ n (fun i a _ => t i n (by omega) le_rfl (by omega)))
    (vanish_low F M _ (n+1) (fun i a _ => t i (n+1) (by omega) (by omega) le_rfl))
  have ge : (cut M (r-1)).obj₃.IsGE r := by
    have b := cut_ge M (r-1)
    rw [sub_add_cancel] at b
    exact b
  have H (i k : ℤ) (a : r < i) (b : i ≤ k) (c : n-1 ≤ k) (d : k ≤ n) :=
    (u i k a b c d).of_iso
      ((F.rightDerived (k-i).toNat).mapIso (rightIso M (r-1) i (by omega)).symm)
  obtain ⟨v⟩ := first_diagonal F _ r n e H
  exact ⟨asIso ((derivedH F n).map (cut M (r-1)).mor₂) ≪≫ v ≪≫
    (F.rightDerived (n-r).toNat).mapIso (rightIso M (r-1) r (by omega)).symm⟩
end Oka.Grauert.Hyper
