module

public import ANNS.ChapterII.RingedSupport

/-! # II.3.105. Local finiteness for sections of an infinite coproduct -/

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

open scoped Classical
open SheafOfModules
variable {I : Type u} {U : Opens X}



abbrev overAdj (U : Opens X) := PresheafOfModules.sheafificationAdjunction.{u}
  (𝟙 (ringAt X U).obj)

theorem support_surj (U : Opens X) (I : Type u) :
    PresheafOfModules.IsLocallySurjective ((J X).over U) (supported U I).ι := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringAt X U).obj)
  let F := localFree U I
  let S := supported U I
  have ep : Epi (L.map S.ι) := by
    constructor
    intro G a b e
    apply ((overAdj U).homEquiv F.val G).injective
    apply (fullyFaithfulForget (ringAt X U)).homEquiv.symm.injective
    apply Sigma.hom_ext
    intro i
    apply (SheafOfModules.forget _).map_injective
    have he := congrArg ((overAdj U).homEquiv S.toPresheafOfModules G) e
    erw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_left] at he
    exact congrArg (gen U i ≫ ·) he
  have : IsIso (L.map S.ι) := isIso_of_mono_of_epi _
  have eq := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{u}
    (𝟙 (ringAt X U).obj)
  have h : ((J X).over U).W ((PresheafOfModules.toPresheaf _).map S.ι) :=
    (congrArg (fun W ↦ W S.ι) eq).mpr this
  exact h.isLocallySurjective

theorem support_near (V : Over U) (x : X) (hx : x ∈ V.left)
    (a : (localFree U I).val.obj (op V)) :
    ∃ (D : Over U) (k : D ⟶ V), x ∈ D.left ∧
      (localFree U I).val.map k.op a ∈ (supported U I).obj (op D) := by
  have he := (support_surj U I).imageSieve_mem (U := V) a
  rw [GrothendieckTopology.mem_over_iff] at he
  obtain ⟨W,k,⟨D,m,n,⟨b,hb⟩,_⟩,hx⟩ := he x hx
  refine ⟨D,m,n.le hx,?_⟩
  exact (show b.val = (localFree U I).val.map m.op a from hb) ▸ b.property

end Twist
end Descent
end ANNS.ChapterII.Ringed
