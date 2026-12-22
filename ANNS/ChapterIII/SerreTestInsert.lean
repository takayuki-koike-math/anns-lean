module

public import ANNS.ChapterIII.SerreLFProbe

/-! # ANNS III.2.132. Insertion of a test in one coordinate of a frame. -/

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

/-- A global LF test viewed as a smooth form. -/
def readLF (p q : ℕ) : C.LF p q L →ₗ[ℂ] P.Form ⊤ p q :=
  (C.readForm p q).toLinearMap.comp (C.into p q L).toLinearMap

theorem readLF_injective : Injective (readLF C L p q) :=
  (C.readForm p q).injective.comp (show Injective (C.into p q L) from Subtype.val_injective)

def atLF (p q : ℕ) (c : P.Display) (x : X) (i : Fin r) :
    C.LF p q L →ₗ[ℂ] Alg c.dim where
  toFun v := Form.point (readLF C L p q v) c x i
  map_add' v w := by rw [map_add,Form.point_add]
  map_smul' z v := by rw [map_smul,Form.point_smul,RingHom.id_apply]

theorem atLF_probe (φ : Bidegree.Test a.val.domain) (c : P.Display) {x : X}
    (hx : x ∈ c.base) (i : Fin r) :
    atLF C L p q c x i (probeLF C L a s φ) =
      φ (a.val.e x) • frameValue a s c x i :=
  read_probe C a s φ c hx i

theorem atLF_probe_here (φ : Bidegree.Test a.val.domain) {x : X}
    (hx : x ∈ a.val.base) (i : Fin r) :
    atLF C L p q a.val x i (probeLF C L a s φ) =
      φ (a.val.e x) • DisplayProbe.unit s i := by
  change Form.point (C.readForm p q ((C.readForm p q).symm (piece a s φ))) _ _ _ = _
  rw [LinearEquiv.apply_symm_apply,piece_here a s _ hx]

/-- Insert one test-valued component, projecting to bidegree (p,q). -/
def testInsert (p q : ℕ) (i : Fin r) : Tests a.val.domain →ₗ[ℂ] C.LF p q L :=
  ∑ J : Index p a.val.dim, ∑ K : Index q a.val.dim,
    (probeLF C L a ⟨i,J,K⟩).toLinearMap.comp (readCoeff J K)

theorem testInsert_basic (i : Fin r) (J : Index p a.val.dim) (K : Index q a.val.dim)
    (φ : Bidegree.Test a.val.domain) :
    testInsert C L a p q i (φ ⊗ₜ[ℂ] monomial J K) = probeLF C L a ⟨i,J,K⟩ φ := by
  simp [testInsert,LinearMap.sum_apply,readCoeff_basic,ite_and,apply_ite]

end ANNS.ChapterIII.SupportDuality

