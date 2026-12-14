module

public import ANNS.ChapterI.MonoDegreeOne

/-! # I.7.32 — abelian flat bundles, characters and singular cohomology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open ANNS.AlgebraicTopology
variable {X : Type*} [TopologicalSpace X] (b : X) (G : Type*) [CommGroup G]

theorem conjugate_iff_eq (ρ σ : Rep b G) : Conjugate ρ σ ↔ ρ = σ := by
  constructor
  · rintro ⟨g,hg⟩
    ext a
    rw [hg,mul_comm g,mul_assoc,mul_inv_cancel,mul_one]
  · rintro rfl
    exact conj_equivalence.refl _

def representatives : RepClasses b G ≃ Rep b G where
  toFun := Quotient.lift id (fun ρ σ h ↦ (conjugate_iff_eq b G ρ σ).mp h)
  invFun := Quotient.mk (conjugacy b G)
  left_inv x := Quotient.inductionOn x fun _ ↦ rfl
  right_inv _ := rfl

def usual : Rep b G ≃ (Pi1 X b →* G) where
  toFun ρ := {
    toFun g := ρ (MulOpposite.op g)
    map_one' := ρ.map_one
    map_mul' a b := by rw [MulOpposite.op_mul,map_mul,mul_comm] }
  invFun ρ := {
    toFun g := ρ g.unop
    map_one' := ρ.map_one
    map_mul' a b := by rw [MulOpposite.unop_mul,map_mul,mul_comm] }
  left_inv _ := rfl
  right_inv _ := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (F : Type*) [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] [FaithfulSMul G F]

def abelian (h : SimpleNeighborhoods X) : Classes X G F ≃ (Pi1 X b →* G) :=
  ((lemma_7_31 b h).trans (representatives b G)).trans (usual b G)

theorem abelian_apply (h : SimpleNeighborhoods X) (P : Presented X G F) (a : Pi1 X b) :
    abelian b G F h (Quotient.mk (iso X G F) P) a = P.monodromy b (MulOpposite.op a) := rfl

section Small
variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (y : Y) (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (V : Type*) [TopologicalSpace V] [MulAction A V] [ContinuousSMul A V] [FaithfulSMul A V]

def remark_7_32 (h : SimpleNeighborhoods Y) :
    Classes Y A V ≃ SingularCohomology Y (Additive A) 1 :=
  (abelian y A V h).trans (characterCohomology y A)

theorem eval_remark_7_32 (h : SimpleNeighborhoods Y) (P : Presented Y A V) (a : Pi1 Y y) :
    evalSingular Y (Additive A) 1 (remark_7_32 y A V h (Quotient.mk (iso Y A V) P))
      (Hurewicz.map y a).toAdd = Additive.ofMul (P.monodromy y (MulOpposite.op a)) := by
  let e := Equiv.ofBijective _ (evaluation_one (X := Y) (Additive A))
  let χ := abelian y A V h (Quotient.mk (iso Y A V) P)
  change e (e.symm (induced y A χ)) (Hurewicz.map y a).toAdd = _
  rw [e.apply_symm_apply,induced_map]
  rfl

end Small

end ANNS.CousinData.Flat
