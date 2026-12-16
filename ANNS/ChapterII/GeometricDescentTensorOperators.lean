module

public import ANNS.ChapterII.GeometricDescentOperators
public import ANNS.ChapterII.RankDescentTensorSection

/-! # ANNS II.3.103. The operator bundle realizes the sheafified tensor, with the rank-one formula on each fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open InternalHom (homSheaf atOpen)
variable {V W L : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    {P : Regular B V} {Q : Regular B W} {Z : Regular B L} {actOn : ∀ x, L x → V x → W x}
variable {L' : S → Type} [∀ x, AddCommGroup (L' x)] [∀ x, Module ℂ (L' x)]
    {D' : Regular B L'} {pair : ∀ x, L' x → V x → ℂ}
namespace Operators
variable (a : Operators P Q Z actOn) (b : Duality P D' pair)

include a in
theorem finite : FiniteLocallyFree P.sheaf :=
  locally_trivial_iff.mpr (fun x ↦ ⟨a.patch x,a.mem x,a.srcRank x,⟨(a.basis x).source⟩⟩)

def tensorIso : (Modules.tensor D'.sheaf).obj Q.sheaf ≅ Z.sheaf :=
  (tensorSecond Q.sheaf).mapIso b.iso ≪≫
    (InternalHom.tensorIso (InternalHom.framed a.finite)).app Q.sheaf ≪≫ a.iso.symm

theorem tensorIso_pure (w : sec Q.sheaf U) (φ : sec D'.sheaf U) :
    a.iso.hom.val.app (op U) ((a.tensorIso b).hom.val.app (op U) (pureTensor w φ)) =
      InternalHom.rankOne w (b.iso.hom.val.app (op U) φ) := by
  have he : (a.tensorIso b).hom ≫ a.iso.hom =
      (tensorSecond Q.sheaf).map b.iso.hom ≫ (InternalHom.pairing P.sheaf).app Q.sheaf := by
    simp [tensorIso,InternalHom.tensorIso]
  refine (congrArg (fun f ↦ f.val.app (op U) (pureTensor w φ)) he).trans ?_
  change ((InternalHom.pairing P.sheaf).app Q.sheaf).val.app (op U)
    (((tensorSecond Q.sheaf).map b.iso.hom).val.app (op U) (pureTensor w φ)) = _
  rw [pureTensor_second,pairing_pure]

theorem tensorIso_apply (w : sec Q.sheaf U) (φ : sec D'.sheaf U)
    (x : U) (v : V x.val) :
    actOn x.val (Z.ev ((a.tensorIso b).hom.val.app (op U) (pureTensor w φ)) x) v =
      pair x.val (D'.ev φ x) v • Q.ev w x := by
  let h : U ⊓ a.patch x.val ≤ U := inf_le_left
  let k : U ⊓ a.patch x.val ≤ a.patch x.val := inf_le_right
  let y : ↥(U ⊓ a.patch x.val) := ⟨x.val,x.property,a.mem x.val⟩
  let e := (a.basis x.val).e
  let t := e.constantSection k (e.read x.val v)
  have hv : P.ev t y = v := e.left x.val (a.mem x.val) v
  have he := a.iso_apply ((a.tensorIso b).hom.val.app (op U) (pureTensor w φ)) h t y
  rw [a.tensorIso_pure,InternalHom.rankOne_apply,hv] at he
  have hp := b.iso_apply φ h t y
  rw [hv] at hp
  exact he.symm.trans (congrArg (· • Q.ev w x) hp)

end Operators

end ANNS.ChapterII.Ringed.GeometricDescent
