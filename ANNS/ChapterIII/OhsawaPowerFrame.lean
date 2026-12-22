module

public import ANNS.ChapterIII.OhsawaCutSupport

/-! # ANNS III.2.194. Compatible holomorphic frames on positive powers of a line bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L

def oneFrame (A : Atlas X) (U : Opens X) : (HolBundle.Line.trivial A).data.Frame U where
  basis _ := Pi.basisFun ℂ (Fin 1)
  sections j := by
    apply ((HolBundle.Line.trivial A).data.section_criterion _
      (fun _ => (Pi.basisFun ℂ (Fin 1)) j) (fun _ => rfl)).mpr
    exact fun _ _ => ProductBundle.good_iff.mpr (Atlas.good_const _)

theorem one_write (hx : x ∈ U) :
    (oneFrame A U).write x (Pi.single 0 1) = (Pi.single 0 1 : H 1) := by
  rw [Frame.column _ hx]
  exact Pi.basisFun_apply _ _ _

theorem size_one (A : Atlas X) (hx : x ∈ U) :
    size (HolBundle.Line.trivial A) (unitMetric A) (oneFrame A U) x = 1 := by
  rw [size,one_write hx]
  refine (congrArg Complex.re ((IsUnitaryFlat.trivial A 1).orthonormal ()
    (x:=x) trivial (Pi.single 0 1) (Pi.single 0 1))).trans ?_
  rw [ProductBundle.read]
  simp [OneOne.h,HermitianSignature.matrixForm]

def onSmaller {T : Opens X} (f : L.data.Frame T) (l : U ≤ T) : L.data.Frame U where
  basis y := f.basis ⟨y.val,l y.property⟩
  sections j := by
    apply (L.data.section_criterion _ (fun x => f.write x (Pi.single j 1))
      (fun y => f.column (l y.property) j)).mpr
    exact fun _ hx => f.column_good (l hx) j

def productFrame : (HolBundle.Line.tensor L N).data.Frame U :=
  onSmaller (L:=HolBundle.Line.tensor L N) (frameTensor L N F G) (le_inf le_rfl le_rfl)

theorem product_write (hx : x ∈ U) :
    (productFrame F G).write x (Pi.single 0 1) =
      F.write x (Pi.single 0 1) ⊗ₜ[ℂ] G.write x (Pi.single 0 1) := by
  rw [Frame.column _ hx,F.column hx,G.column hx]
  have e := frameTensor_apply L N F G ⟨x,hx,hx⟩ 0 0
  rw [show finProdFinEquiv ((0 : Fin 1),(0 : Fin 1)) = 0 from by decide] at e
  exact e

def powerFrame : (j : ℕ) → (E j).data.Frame U
  | 0 => oneFrame A U
  | j + 1 => productFrame (L:=E j) (powerFrame j) F

end ANNS.ChapterIII.Ohsawa




