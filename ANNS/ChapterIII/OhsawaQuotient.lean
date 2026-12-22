module

public import ANNS.ChapterIII.OhsawaRegularity

/-! # ANNS III.2.194. Restriction divided by the j-th power of a nowhere-vanishing frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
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
variable (g : Fundamental.Metric b) (h : L.data.Metric) (k : N.data.Metric)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0)
    (ht : 0 < t)
variable {F g h} (D : Prepared L h F g s t c W)
    {ρ : ℝ}

abbrev ScalarHol (A : Atlas X) (U : Opens X) (p : ℕ) := (HolBundle.Line.trivial A).data.Kernel U p

def restrictHol (U : Opens X) (w : L.data.Kernel ⊤ p) : L.data.Kernel U p := by
  refine ⟨onOpen U w.val,?_⟩
  change onOpen U (L.data.dbar ⊤ p 0 w.val) = 0
  rw [show L.data.dbar ⊤ p 0 w.val = 0 from w.property,map_zero]

def divide (F : L.data.Frame U) (j : ℕ) (w : (E j).data.Kernel ⊤ p) : ScalarHol A U p :=
  holomorphic (powerFrame F j) (oneFrame A U) (restrictHol U w)

theorem divide_inverse (F : L.data.Frame U) (j : ℕ) (w : (E j).data.Kernel ⊤ p) :
    liftPower F j (divide F j w) = restrictHol U w := by
  apply Subtype.ext
  exact (frames (powerFrame F j) (oneFrame A U) p 0).left_inv _

def coeffLin (F : L.data.Frame U) (b : A.Pure n) (p q : ℕ) (x : X) :
    L.data.Form U p q →ₗ[ℂ] Alg n where
  toFun v := coeff F b v x
  map_add' _ _ := Form.point_add _ _ _ _ _
  map_smul' _ _ := Form.point_smul _ _ _ _ _

theorem coeff_sub (F : L.data.Frame U) (v w : L.data.Form U p q) (x : X) :
    coeff F b (v-w) x = coeff F b v x - coeff F b w x :=
  map_sub (coeffLin F b p q x) v w

theorem coeff_truncate (F : L.data.Frame U) (v : L.data.Form U p q)
    (hx : x ∈ U) (e : 2*t ≤ s x) :
    coeff F b (onOpen U (truncate d z ht v)) x = coeff F b v x := by
  rw [coeff,coeff,truncate,read_cut _ _ _ _ _ _ (b.mem x) hx,
    shell_one ht e,Complex.ofReal_one,one_smul]

theorem coeff_divide (F : L.data.Frame U) (j : ℕ) (w : (E j).data.Kernel ⊤ p) (hx : x ∈ U) :
    coeff (oneFrame A U) b (divide F j w).val x =
      coeff (powerFrame F j) b (onOpen U w.val) x :=
  coeff_convert (powerFrame F j) (oneFrame A U) _ hx

end ANNS.ChapterIII.Ohsawa

