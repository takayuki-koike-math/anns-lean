module

public import Oka.HyperEdge

/-! Last truncation and the top edge of derived cohomology under two adjacent vanishings. -/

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

omit [EnoughInjectives C] in
theorem last_le (M : DerivedCategory.Plus C) (u : ℤ) [M.IsLE u] :
    (cut M (u-1)).obj₃.IsLE u :=
  (DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp ((DerivedCategory.isLE_iff _ _).mpr
    (fun i e => (M.isZero_homology_of_isLE u i e).of_iso (rightIso M (u-1) i (by omega)).symm))

omit [EnoughInjectives C] in
theorem last_layer (M : DerivedCategory.Plus C) (u : ℤ) [M.IsLE u] :
    Nonempty ((cut M (u-1)).obj₃ ≅ (DerivedCategory.Plus.singleFunctor C u).obj (coh M u)) := by
  let _ := last_le M u
  have v : (cut M (u-1)).obj₃.IsGE u := by
    have e := cut_ge M (u-1)
    rw [sub_add_cancel] at e
    exact e
  obtain ⟨e⟩ := pure (cut M (u-1)).obj₃ u
  exact ⟨e ≪≫ (DerivedCategory.Plus.singleFunctor C u).mapIso
    (rightIso M (u-1) u (by omega)).symm⟩

theorem top (M : DerivedCategory.Plus C) (u : ℤ) [M.IsLE u] (d : ℕ)
    (a : IsZero ((derivedH F (u+d)).obj (cut M (u-1)).obj₁))
    (b : IsZero ((derivedH F (u+d+1)).obj (cut M (u-1)).obj₁)) :
    Nonempty ((derivedH F (u+d)).obj M ≅ (F.rightDerived d).obj (coh M u)) := by
  let _ := right_edge F _ (distinguished M (u-1)) (u+d) a b
  obtain ⟨e⟩ := last_layer M u
  exact ⟨asIso ((derivedH F (u+d)).map (cut M (u-1)).mor₂) ≪≫
    (derivedH F (u+d)).mapIso e ≪≫ singleAt F (coh M u) u (u+d) d rfl⟩
end Oka.Grauert.Hyper
