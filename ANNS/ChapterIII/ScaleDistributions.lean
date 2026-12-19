module

public import ANNS.ChapterIII.AntiholomorphicDegree
public import ANNS.ChapterIII.TestExtensionMap
public import ANNS.ChapterIII.WeightedSubstitution
public import ANNS.ChapterIII.CurrentPullType

/-! # ANNS III.2.114. Multiplication of currents is transposed to smooth multiplication on tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

def scaleTest (a : Scalar Ω) : Test Ω →L[ℂ] Test Ω :=
  Transport.testCLM (Biholomorphic.refl Ω.isOpen) a.property.1

theorem scaleTest_apply (a : Scalar Ω) (φ : Test Ω) (z : H n) :
    scaleTest a φ z = a.val z * φ z := by
  by_cases hz : z ∈ Ω
  · exact Transport.testCLM_apply _ _ φ hz
  · rw [(scaleTest a φ).zero_on_compl hz,φ.zero_on_compl hz,Pi.zero_apply,mul_zero]

def scaleDistr (a : Scalar Ω) : Module.End ℂ (Current Ω) :=
  (ANNS.Distribution.extend (scaleTest a)).toLinearMap

def testField (a : Scalar Ω) : Module.End ℂ (Field (Test Ω) n) :=
  TensorProduct.map (scaleTest a).toLinearMap LinearMap.id

def currentField (a : Scalar Ω) : Module.End ℂ (Field (Current Ω) n) :=
  TensorProduct.map (scaleDistr a) LinearMap.id

theorem ev_testField (a : Scalar Ω) (η : Field (Test Ω) n) (z : H n) :
    Frame.ev z (testField a η) = a.val z • Frame.ev z η := by
  induction η using TensorProduct.inductionOn with
  | tmul φ v =>
    rw [testField,TensorProduct.map_tmul,Frame.ev_simple,Frame.ev_simple,
      ContinuousLinearMap.coe_coe,scaleTest_apply,mul_smul,LinearMap.id_apply]
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,smul_add]

theorem currentField_type (a : Scalar Ω) {S : Field (Current Ω) n}
    (hs : S ∈ forms (Current Ω) n p q) :
    currentField a S ∈ forms (Current Ω) n p q := map_coefficients _ hs

theorem action_currentField (a : Scalar Ω) (S : Field (Current Ω) n) (η : Field (Test Ω) n) :
    action Ω (currentField a S) η = action Ω S (testField a η) := by
  induction S using TensorProduct.inductionOn with
  | tmul T w =>
    induction η using TensorProduct.inductionOn with
    | tmul φ v =>
      rw [currentField,TensorProduct.map_tmul,action_basic,testField,TensorProduct.map_tmul,
        action_basic]
      rfl
    | add u v hu hv => rw [map_add,hu,hv,map_add,map_add]
  | add b c hb hc => rw [map_add,map_add,LinearMap.add_apply,hb,hc,map_add,LinearMap.add_apply]

end ANNS.ChapterIII.LocalDolbeault
