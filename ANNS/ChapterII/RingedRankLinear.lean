module

public import ANNS.ChapterII.RingedRankGerms

/-! # II.3.103. Linearity and simultaneous representatives on a common neighborhood -/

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

include hx in
theorem rep (z : stalk M x) :
    ∃ (T : Opens X), T ≤ U ∧ ∃ (ht : x ∈ T) (a : sec M T), germ M ht a = z :=
  TopCat.Presheaf.exists_le_germ_eq (X := X.carrier) M.val.presheaf z hx

def linear (hx : x ∈ U) :
    stalk M x →ₗ[X.presheaf.stalk x] (I → X.presheaf.stalk x) where
  toFun := vector e hx
  map_add' z w := by
    obtain ⟨T,k,ht,a,rfl⟩ := rep hx z
    obtain ⟨D,l,hd,b,rfl⟩ := rep hx w
    have hf : x ∈ T ⊓ D := ⟨ht,hd⟩
    let m : T ⊓ D ≤ U := inf_le_left.trans k
    funext j
    rw [Pi.add_apply,← germ_res inf_le_left a hf,← germ_res inf_le_right b hf,
      ← map_add,vector_germ e hx m,vector_germ e hx m,vector_germ e hx m,map_add,
      Pi.add_apply,map_add]
  map_smul' r z := by
    obtain ⟨T,k,ht,a,rfl⟩ := rep hx z
    obtain ⟨D,l,hd,s,rfl⟩ := X.presheaf.exists_le_germ_eq r ht
    let m := l.trans k
    funext j
    change vector e hx (germR hd s • germ M ht a) j = germR hd s • vector e hx (germ M ht a) j
    rw [← germ_res l a hd,← germ_smul,vector_germ e hx m,vector_germ e hx m,
      map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]

theorem common (W : I → Opens X) (h : ∀ i, x ∈ W i) : x ∈ iInf W := by
  change x ∈ ((iInf W : Opens X) : Set X)
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr h

include hx in
theorem simultaneous (w : I → X.presheaf.stalk x) :
    ∃ T ≤ U, ∃ (ht : x ∈ T) (a : I → R X T), ∀ j, germR ht (a j) = w j := by
  choose W k h s hs using fun i ↦ X.presheaf.exists_le_germ_eq (w i) hx
  have ht : x ∈ U ⊓ iInf W := ⟨hx,common W h⟩
  let l (j : I) : U ⊓ iInf W ≤ W j := inf_le_right.trans (iInf_le W j)
  exact ⟨_,inf_le_left,ht,fun j ↦ resR (l j) (s j),fun j ↦
    (germR_res (l j) (s j) ht).trans (hs j)⟩

theorem surjective : Function.Surjective (linear e hx) := by
  intro w
  obtain ⟨T,k,ht,a,ha⟩ := simultaneous hx w
  refine ⟨germ M ht ((coords e k).symm a),?_⟩
  funext j
  exact (vector_germ e hx k ht _ j).trans
    (by rw [LinearEquiv.apply_symm_apply,ha])

end LocalCoordinates


end Twist
end Descent
end ANNS.ChapterII.Ringed
