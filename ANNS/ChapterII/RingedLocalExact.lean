module

public import ANNS.ChapterII.RingedLocalLimits
public import Mathlib.Topology.Sheaves.LocallySurjective

/-! # II.3.105. A criterion for flatness using sections on trivializing opens -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

abbrev LocSurj (f : A ⟶ B) :=
  Presheaf.IsLocallySurjective (J X) ((PresheafOfModules.toPresheaf (ring X).obj).map f)

theorem epi_of_surj (f : A ⟶ B) (h : LocSurj f) : Epi ((sheafify X).map f) := by
  apply (SheafModules.toTopSheaf (ring X)).epi_of_epi_map
  exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} ((presheafToSheaf (J X) AddCommGrpCat.{u}).map
    ((PresheafOfModules.toPresheaf (ring X).obj).map f))).mp
    ((Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).mpr h)

theorem tensor_lift (E : Modules.Mod X) (f : M ⟶ N) [Epi f] (T : Opens X)
    (x : ev (prod (base N) E) T) (p : X) (h : p ∈ T) :
    ∃ (U : Opens X) (m : U ≤ T) (y : ev (prod (base M) E) U),
      ((before E).map f).app (op U) y = rest m x ∧ p ∈ U := by
  change sec N T ⊗[R X T] sec E T at x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      have H := (TopCat.Sheaf.isLocallySurjective_iff_epi
        ((SheafModules.toTopSheaf (ring X)).map f)).mpr inferInstance
      obtain ⟨U,m,⟨y,hy⟩,hu⟩ := H.imageSieve_mem a p h
      refine ⟨U,m.le,(y : sec M U) ⊗ₜ[R X U] resM m.le b,?_,hu⟩
      exact congrArg (fun z : sec N U ↦ z ⊗ₜ[R X U] resM m.le b) hy
  | add a b ha hb =>
      obtain ⟨U,m,y,hy,hu⟩ := ha
      obtain ⟨V,n,z,hz,hv⟩ := hb
      let l : U ⊓ V ≤ U := inf_le_left
      let k : U ⊓ V ≤ V := inf_le_right
      refine ⟨_,l.trans m,rest l y + rest k z,?_,hu,hv⟩
      erw [map_add,natural,natural,hy,hz,rest_rest,rest_rest,rest_add]

theorem tensor_epi (E : Modules.Mod X) (f : M ⟶ N) [Epi f] : Epi ((Modules.tensor E).map f) := by
  apply epi_of_surj ((before E).map f)
  constructor
  intro T x p hp
  obtain ⟨U,m,y,hy,hu⟩ := tensor_lift E f T x p hp
  exact ⟨U,homOfLE m,⟨y,hy⟩,hu⟩

theorem flat_of_flat_sections (E : Modules.Mod X) (hp : iSup P = ⊤)
    (h : ∀ i (U : Opens X), U ≤ P i → Module.Flat (R X U) (sec E U)) : Modules.Flat E := by
  have hl := left_of_flat_sections E hp h
  refine ⟨hl,(definition_3_38_right _).mpr ?_⟩
  intro S hs
  have := hs.epi_g
  exact ⟨((definition_3_38_left _).mp hl S hs).1,tensor_epi E S.g⟩

end Twist
end Descent
end ANNS.ChapterII.Ringed
