module

public import ANNS.ChapterIII.DoublePointStalk

/-! # ANNS III.2.31(ii). A nonzero global nilpotent undetected by every complex value -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

def infinitesimal : Sections (power 1).object.space ⊤ := (power 1).restriction ⊤ (variableZ ⊤)

theorem infinitesimal_germ :
    double ((power 1).space.presheaf.germ ⊤ (origin 1) trivial infinitesimal) = ε := by
  rw [← taylor_coord,← double_apply]
  exact congrArg double ((power 1).germRestrict_apply (origin 1) trivial (variableZ ⊤)).symm

theorem eps_ne : (ε : DualNumber ℂ) ≠ 0 :=
  fun he ↦ one_ne_zero (congrArg TrivSqZeroExt.snd he)

theorem infinitesimal_ne : infinitesimal ≠ 0 := by
  intro hz
  apply eps_ne
  rw [← infinitesimal_germ,hz]
  exact (congrArg double (map_zero ((power 1).space.presheaf.germ ⊤ (origin 1) trivial).hom)).trans
    (map_zero _)

theorem infinitesimal_square : infinitesimal ^ 2 = 0 := by
  change (power 1).restriction ⊤ (variableZ ⊤) ^ 2 = 0
  rw [← map_pow,(power 1).kernel_iff]
  exact DefiningIdeal.generated_member (n := 1) (R := line.object)
    (fun _ : Fin 1 ↦ variableZ ⊤ ^ ((1:ℕ)+1)) (0 : Fin 1)

theorem infinitesimal_value (p : (⊤ : Opens (power 1).object.space)) :
    (power 1).object.value p infinitesimal = 0 :=
  eq_zero_of_pow_eq_zero ((map_pow ((power 1).object.value p) infinitesimal 2).symm.trans
    ((congrArg _ infinitesimal_square).trans (map_zero _)))

theorem not_reduced_stalk : ¬ IsReduced (stalk 1) := by
  intro hr
  let a := double.symm ε
  have h : IsNilpotent a := ⟨2,(map_pow double.symm ε 2).symm.trans
    ((congrArg double.symm DualNumber.eps_pow_two).trans (map_zero _))⟩
  exact eps_ne (double.symm.injective (h.eq_zero.trans (map_zero double.symm).symm))

theorem not_reduced : ¬ Reduced (power 1).object := fun h ↦ not_reduced_stalk (h (origin 1))

theorem singular : SingularAt (power 1).object (origin 1) := by
  rintro ⟨n,hn⟩
  obtain ⟨P,_⟩ := hn.patch
  let : IsDomain (stalk 1) := P.domain
  exact not_reduced_stalk inferInstance

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
