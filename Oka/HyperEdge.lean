module

public import Oka.HyperSequence

/-! The lowest cohomology of a right derived functor, and isomorphism criteria for the two maps of any triangle. -/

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
variable (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)

include hT in
theorem left_edge (n : ℤ)
    (a : IsZero ((derivedH F (n-1)).obj T.obj₃)) (b : IsZero ((derivedH F n).obj T.obj₃)) :
    IsIso ((derivedH F n).map T.mor₁) := by
  have u : Mono ((derivedH F n).map T.mor₁) :=
    ((derivedH F 0).homologySequence_mono_shift_map_mor₁_iff T hT (n-1) n
      (by omega)).mpr (a.eq_of_src _ _)
  have v : Epi ((derivedH F n).map T.mor₁) :=
    ((derivedH F 0).homologySequence_epi_shift_map_mor₁_iff T hT n).mpr (b.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

include hT in
theorem right_edge (n : ℤ)
    (a : IsZero ((derivedH F n).obj T.obj₁)) (b : IsZero ((derivedH F (n+1)).obj T.obj₁)) :
    IsIso ((derivedH F n).map T.mor₂) := by
  have u : Mono ((derivedH F n).map T.mor₂) :=
    ((derivedH F 0).homologySequence_mono_shift_map_mor₂_iff T hT n).mpr (a.eq_of_src _ _)
  have v : Epi ((derivedH F n).map T.mor₂) :=
    ((derivedH F 0).homologySequence_epi_shift_map_mor₂_iff T hT n (n+1) rfl).mpr
      (b.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem bottom (M : DerivedCategory.Plus C) (l : ℤ) [M.IsGE l] :
    Nonempty ((derivedH F l).obj M ≅ (F.rightDerived 0).obj (coh M l)) := by
  let _ := cut_ge M l
  let _ := left_edge F _ (distinguished M l) l
    (below F _ (l+1) (l-1) (by omega)) (below F _ (l+1) l (by omega))
  obtain ⟨e⟩ := layer M l
  exact ⟨(asIso ((derivedH F l).map (cut M l).mor₁)).symm ≪≫
    (derivedH F l).mapIso e ≪≫ singleAt F (coh M l) l l 0 (by omega)⟩
end Oka.Grauert.Hyper
