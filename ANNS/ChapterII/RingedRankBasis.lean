module

public import ANNS.ChapterII.RingedRankLinear

/-! # II.3.103. The induced basis on the module stalk -/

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

open SheafOfModules
namespace LocalCoordinates
variable {I : Type u} [Finite I]

variable {x : X} (e : Trivialization M U I) (hx : x ∈ U)

theorem simultaneous_eq {T : Opens X} (ht : x ∈ T)
    (v w : I → R X T) (h : ∀ j, germR ht (v j) = germR ht (w j)) :
    ∃ (D : Opens X) (k : D ≤ T), x ∈ D ∧ ∀ j, resR k (v j) = resR k (w j) := by
  choose W hw m l he using fun j ↦ X.presheaf.germ_eq x ht ht (v j) (w j) (h j)
  have hd : x ∈ T ⊓ iInf W := ⟨ht,common W hw⟩
  refine ⟨_,inf_le_left,hd,?_⟩
  intro j
  let k : T ⊓ iInf W ≤ W j := inf_le_right.trans (iInf_le W j)
  have hc := congrArg (resR k) (he j)
  change X.presheaf.map (homOfLE k).op (X.presheaf.map (m j).op (v j)) =
    X.presheaf.map (homOfLE k).op (X.presheaf.map (l j).op (w j)) at hc
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← X.presheaf.map_comp,← X.presheaf.map_comp] at hc
  exact hc

theorem injective : Function.Injective (linear e hx) := by
  intro z w
  obtain ⟨T,k,ht,a,rfl⟩ := rep hx z
  obtain ⟨D,l,hd,b,rfl⟩ := rep hx w
  have hf : x ∈ T ⊓ D := ⟨ht,hd⟩
  let m : T ⊓ D ≤ U := inf_le_left.trans k
  rw [← germ_res inf_le_left a hf,← germ_res inf_le_right b hf]
  intro h
  let u := resM (D := T ⊓ D) inf_le_left a
  let v := resM (D := T ⊓ D) inf_le_right b
  obtain ⟨V,r,hv,he⟩ := simultaneous_eq hf (coords e m u) (coords e m v) (fun j ↦
    (vector_germ e hx m hf u j).symm.trans ((congrFun h j).trans (vector_germ e hx m hf v j)))
  have ha : resM r u = resM r v := by
    apply (coords e (r.trans m)).injective
    funext j
    exact (coords_res e m r u j).trans ((he j).trans (coords_res e m r v j).symm)
  exact (germ_res r u hv).symm.trans ((congrArg (germ M hv) ha).trans (germ_res r v hv))

def stalkEquiv (hx : x ∈ U) :
    stalk M x ≃ₗ[X.presheaf.stalk x] (I → X.presheaf.stalk x) :=
  LinearEquiv.ofBijective (linear e hx) ⟨injective e hx,surjective e hx⟩

open scoped Classical

def basis (hx : x ∈ U) : Module.Basis I (X.presheaf.stalk x) (stalk M x) :=
  let _ := Fintype.ofFinite I
  (Pi.basisFun (X.presheaf.stalk x) I).map (stalkEquiv e hx).symm

theorem germ_formula (h : T ≤ U) (ht : x ∈ T) (a : sec M T) (j : I) :
    stalkEquiv e hx (germ M ht a) j = germR ht (coords e h a j) :=
  vector_germ e hx h ht a j

end LocalCoordinates


end Twist
end Descent
end ANNS.ChapterII.Ringed
