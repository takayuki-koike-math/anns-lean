module

public import ANNS.ChapterIII.SerreDisplayOverlap

/-! # ANNS III.2.132. A closed graph argument on scalar test functions with fixed support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise

open ANNS.SmoothVectorSupported
variable {m : ℕ} {Ω : Opens (H m)} {p q : ℕ}
variable {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]

theorem continuous_test_of_values (S : E →ₗ[ℂ] Test Ω) (K : Compacts (H m))
    (hK : (K : Set (H m)) ⊆ Ω) (hs : ∀ v, tsupport (S v) ⊆ K)
    (hc : ∀ z ∈ Ω, Continuous (fun v => S v z)) : Continuous S := by
  let := ANNS.SmoothVectorSupported.completeSpace (F := ℂ) K
  let := ANNS.SmoothVectorSupported.firstCountable (F := ℂ) K
  let M : E →ₗ[ℂ] Space (F := ℂ) K := {
    toFun v := ⟨S v,(S v).contDiff,fun _ h => image_eq_zero_of_notMem_tsupport
      (fun hh => h (hs v hh))⟩
    map_add' v w := ContDiffMapSupportedIn.ext fun z => by
      change S (v+w) z = S v z + S w z
      rw [map_add]
      rfl
    map_smul' c v := ContDiffMapSupportedIn.ext fun z => by
      change S (c • v) z = c • S v z
      rw [map_smul]
      rfl }
  have hm (z : H m) : Continuous (fun v => M v z) := by
    by_cases hz : z ∈ Ω
    · exact hc z hz
    exact (continuous_const (y := (0:ℂ))).congr fun v => ((S v).zero_on_compl hz).symm
  have hM : Continuous M := by
    apply ANNS.FrechetClosedGraph.continuous_of_graph_closed (M.restrictScalars ℝ)
    have he : ((M.restrictScalars ℝ).graph : Set (E × Space (F := ℂ) K)) =
        ⋂ z : H m, {w | w.2 z = M w.1 z} := by
      ext w
      rw [SetLike.mem_coe,LinearMap.mem_graph_iff,mem_iInter]
      exact ⟨fun e z => congrArg (fun f : Space (F := ℂ) K => f z) e,
        fun h => ContDiffMapSupportedIn.ext h⟩
    rw [he]
    exact isClosed_iInter fun z => isClosed_eq
      ((show Continuous (fun f : Space (F := ℂ) K => f z) from
        continuous_eval_const z).comp continuous_snd) ((hm z).comp continuous_fst)
  exact (TestFunction.ofSupportedInCLM ℂ (F := ℂ) (n := ⊤) hK).continuous.comp hM

theorem action_test_continuous (R : Currents Ω) (w : Alg m) :
    Continuous (fun φ : Test Ω => action Ω R (φ ⊗ₜ[ℂ] w)) := by
  induction R using TensorProduct.inductionOn with
  | tmul T u =>
    simp only [action_basic]
    exact continuous_const.mul T.continuous
  | add R S h k =>
    simp only [map_add,LinearMap.add_apply]
    exact h.add k

theorem action_of_coefficients {Y : Type} [TopologicalSpace Y]
    (R : Currents Ω) {f : Y → Tests Ω}
    (hf : ∀ v, f v ∈ forms (Test Ω) m p q)
    (h : ∀ (J : Index p m) (K : Index q m), Continuous (fun v => readCoeff J K (f v))) :
    Continuous (fun v => action Ω R (f v)) := by
  refine Continuous.congr (continuous_finsetSum Finset.univ fun J _ =>
    continuous_finsetSum Finset.univ fun K _ =>
      (action_test_continuous R (monomial J K)).comp (h J K)) ?_
  intro v
  simp only [Function.comp_apply,← map_sum,formula_93 (hf v)]

theorem read_include (η : Tests Ω) (J : Index p m) (H' : Index q m) :
    includeTest Ω (readCoeff J H' η) = readCoeff J H' (includeForm Ω η) := by
  induction η using TensorProduct.inductionOn with
  | tmul f w => rw [includeForm_pure,readCoeff_apply,readCoeff_apply,map_smul]
  | add u v h k => rw [map_add,map_add,map_add,map_add,h,k]

theorem test_eval_coeff (η : Tests Ω) (J : Index p m) (H' : Index q m) (z : H m) :
    (readCoeff J H' η) z =
      (exteriorBasis m).coord (Bidegree.code J H') (Bidegree.Frame.ev z η) := by
  change (includeTest Ω (readCoeff J H' η)).val z = _
  rw [read_include,eval_read,Bidegree.Frame.include_ev]

end ANNS.ChapterIII.SupportDuality


