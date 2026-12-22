module

public import ANNS.ChapterIII.SerreTestInsertValues
public import ANNS.ChapterIII.DistributionColumn

/-! # ANNS III.2.132. Local coefficient currents of a continuous functional on compact tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤) (s : Slot a.val.dim r p q)

variable (T : StrongDual ℂ (C.LF p q L)) (i : Fin r)

theorem lf_slots :
    OnSlots p q (T.toLinearMap.comp (testInsert C L a p q i)) := by
  intro J K
  simp only [LinearMap.comp_apply,testInsert_basic]
  exact T.continuous.comp (probeLF C L a ⟨i,J,K⟩).continuous

def readCurrent : DistributionColumn a.val.domain r :=
  fun j => fromSlots (lf_slots C L a T j)

theorem readCurrent_type {k l : ℕ} (hp : k+p = a.val.dim) (hq : l+q = a.val.dim) :
    readCurrent C L a T i ∈ forms (Current a.val.domain) a.val.dim k l :=
  fromSlots_type hp hq _

theorem readCurrent_action {η : Tests a.val.domain}
    (hη : η ∈ forms (Test a.val.domain) a.val.dim p q) :
    action a.val.domain (readCurrent C L a T i) η = T (testInsert C L a p q i η) :=
  fromSlots_action _ hη

theorem readCurrent_probe (J : Index p a.val.dim) (K : Index q a.val.dim)
    (φ : Test a.val.domain) :
    action a.val.domain (readCurrent C L a T i) (φ ⊗ₜ[ℂ] monomial J K) =
      T (probeLF C L a ⟨i,J,K⟩ φ) := by
  rw [readCurrent_action C L a T i (p := p) (q := q)
      (η := φ ⊗ₜ[ℂ] monomial J K) (pure_mem _ _ _),testInsert_basic]

end ANNS.ChapterIII.SupportDuality
