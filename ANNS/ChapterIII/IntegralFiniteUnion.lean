module

public import ANNS.ChapterIII.FiniteExact

/-! # ANNS III.2.56. Integral Mayer–Vietoris for a finite-generation argument -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
namespace ANNS.ChapterIII.FiniteHomology

open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Classical Simplicial

variable {X : Type} [TopologicalSpace X]

def FiniteGroups (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n, Module.Finite ℤ (IntegralSingularHomology X n)

theorem two_sets (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    (ha : FiniteGroups U) (hb : FiniteGroups V) (hi : FiniteGroups ↥(U ∩ V)) :
    FiniteGroups X := by
  let S := sequence coeff.{0} (inSubset X U) (inSubset X V)
  have he : S.ShortExact := shortExact _ _ _
  have hm (n : ℕ) : Module.Finite ℤ (S.X₂.homology n) :=
    middle n (along (localIso X U n).symm (ha n)) (along (localIso X V n).symm (hb n))
  intro n
  apply along (unionIso X U V hu hv hc n)
  cases n with
  | zero =>
    have := he.epi_g
    have hepi := epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
    have := hm 0
    exact Module.Finite.of_surjective (homologyMap S.g 0).hom
      ((ModuleCat.epi_iff_surjective _).mp hepi)
  | succ n =>
    exact extension (he.homology_exact₃ (n+1) n rfl) (hm (n+1))
      (along (overlapIso X U V n).symm (hi n))

theorem transport {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) (h : FiniteGroups Y) :
    FiniteGroups X := fun n ↦
  along (AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv e.toHomotopyEquiv
    coeff.{0} n).symm (h n)

theorem good [ContractibleSpace X] : FiniteGroups X := by
  intro n
  cases n with
  | zero =>
    apply along (integralSingularHomologyZeroIso X).symm
    exact Module.Finite.of_surjective (ULift.moduleEquiv.symm : ℤ ≃ₗ[ℤ] ULift.{0} ℤ).toLinearMap
      ULift.moduleEquiv.symm.surjective
  | succ n =>
    exact vanishing (integralSingularHomology_isZero_of_contractible X _ (Nat.succ_ne_zero n))

theorem empty (X : Type) [TopologicalSpace X] [IsEmpty X] : FiniteGroups X := by
  intro n
  apply vanishing
  change IsZero (((singular X).chainComplex coeff.{0}).homology n)
  have hz : 𝟙 ((singular X).chainComplex coeff.{0}) = 0 := by
    ext i : 1
    apply SSet.chainComplex_hom_ext
    intro s
    let x : SimplexCategory.toTop.{0}.obj ⦋i⦌ := Classical.choice inferInstance
    exact isEmptyElim (s.down.hom x : X)
  rw [IsZero.iff_id_eq_zero,← homologyMap_id,hz,homologyMap_zero]

end ANNS.ChapterIII.FiniteHomology
