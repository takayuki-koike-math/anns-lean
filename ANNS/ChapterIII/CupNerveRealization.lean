module

public import ANNS.ChapterIII.CupOrderedLabels
public import ANNS.ChapterIII.CupLocalParameters

/-! # Realization of ordered labels in the charted chain complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


open ChartedSubdivision LocalChains

namespace OrderedCarrier
open VertexTuples SmallCarrier
variable {I : Type} {U : I → Opens M}

/-- Only tuples supported inside one actual intersection are used. -/
def Common (U : I → Opens M) (v : Fin (q+1) → I) : Prop :=
  ∃ x : M, ∀ j, x ∈ U (v j)

theorem Common.face {v : Fin (q+2) → I} (h : Common U v) (i : Fin (q+2)) :
    Common U (v ∘ i.succAbove) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun j => hx (i.succAbove j)⟩

structure Realizer (A : Atlas M) (U : I → Opens M) where
  obj : ∀ {q : ℕ} (v : Fin (q+1) → I), Common U v → (Space A) _⦋q⦌
  face : ∀ {q : ℕ} (v : Fin (q+2) → I) (h : Common U v) (i : Fin (q+2)),
    (Space A).δ i (obj v h) = obj (v ∘ i.succAbove) (h.face i)

namespace Realizer
variable (R : Realizer A U)

def send (q : ℕ) : Chains I q →ₗ[ℤ] C A q :=
  SimplicialChains.lift (simplicial I) q fun v =>
    if h : Common U v then generator (R.obj v h) else 0

theorem send_gen (v : Fin (q+1) → I) (h : Common U v) :
    R.send q (vc v) = generator (R.obj v h) := by
  rw [send,vc,SimplicialChains.lift_generator,dite_eq_left h]

theorem send_boundary_gen (v : Fin (q+2) → I) (h : Common U v) :
    LocalChains.d q (R.send (q+1) (vc v)) = R.send q (VertexTuples.boundary I q (vc v)) := by
  rw [send_gen _ _ h]
  change ((integerComplex (Space A)).d (q+1) q).hom
    (SimplicialChains.generator (Space A) (R.obj v h)) = _
  rw [VertexTuples.boundary,vc,SimplicialChains.boundary_generator,
    SimplicialChains.boundary_generator,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,face_apply]
  change _ • SimplicialChains.generator (Space A) ((Space A).δ i (R.obj v h)) =
    _ • R.send q (vc (v ∘ i.succAbove))
  rw [R.face,send_gen _ _ (h.face i)]
  rfl

variable [LinearOrder I] {D : Diagram A Y} {l : Y _⦋0⦌ → I}

def carried (l : Y _⦋0⦌ → I) : Maps A Y :=
  fun q => (R.send q).comp (op l q)

omit [LinearOrder I] in
theorem common_of_small (hs : D.Small U l) (s : Y _⦋q⦌)
    {v : Fin (p+1) → I} (hv : ∀ j, v j ∈ lab l s) : Common U v := by
  obtain ⟨x,hx⟩ := GeometricIteration.simplex_inside q
  refine ⟨D.param s x,fun j => ?_⟩
  obtain ⟨i,e⟩ := hv j
  rw [← e]
  exact hs s i (interior_subset hx)

theorem carried_boundary (hs : D.Small U l) (z : Chain Y (q+1)) :
    LocalChains.d q (R.carried l (q+1) z) = R.carried l q (delta Y q z) := by
  let F := (LocalChains.d q).comp (R.send (q+1))
  let G := (R.send q).comp (VertexTuples.boundary I q)
  have h : (F - G).comp (op l (q+1)) = 0 := by
    apply SimplicialChains.linearMap_ext
    intro s
    have hm : withinSet (lab l s) (q+1) ≤ (F-G).ker := by
      apply SimplicialChains.supported_le
      intro v hv
      exact sub_eq_zero.mpr (R.send_boundary_gen v (common_of_small hs s hv.2))
    exact hm (op_mem l (q+1) s)
  have e : F (op l (q+1) z) = G (op l (q+1) z) := sub_eq_zero.mp (DFunLike.congr_fun h z)
  exact e.trans (congrArg (R.send q) (op_boundary l q z))

theorem carried_aug (hs : D.Small U l) (s : Y _⦋0⦌) :
    aug A 0 (R.carried l 0 (unitChain Y s)) = 1 := by
  have h : Common U (labels l s) := common_of_small hs s (fun i => ⟨i,rfl⟩)
  rw [carried,LinearMap.comp_apply,op_zero,R.send_gen _ h,aug_gen]

theorem carried_mem (hs : D.Small U l) (s : Y _⦋q⦌) (W : Submodule ℤ (C A q))
    (h : ∀ (v : Fin (q+1) → I) (hv : Common U v),StrictMono v →
      (∀ j,v j ∈ lab l s) → generator (R.obj v hv) ∈ W) :
    R.carried l q (unitChain Y s) ∈ W := by
  refine SimplicialChains.map_supported (simplicial I) q
    (fun v => StrictMono v ∧ ∀ j,v j ∈ lab l s) W (R.send q) ?_ (op_mem l q s)
  intro v hv
  have hc := common_of_small hs s hv.2
  change R.send q (vc v) ∈ W
  rw [send_gen _ _ hc]
  exact h v hc hv.1 hv.2

abbrev Top (U : I → Opens M) (p : ℕ) := {v : Fin (p+1) → I // StrictMono v ∧ Common U v}

theorem top_expansion [Fintype I] (hs : D.Small U l) (z : Chain Y p) :
    ∃ c : Top U p → ℤ,
      R.carried l p z = chain (fun v : Top U p => R.obj v.val v.property.2) c := by
  let a := fun v : Top U p => generator (R.obj v.val v.property.2)
  let W := Submodule.span ℤ (range a)
  have hm : R.carried l p z ∈ W := by
    apply ANNS.SimplicialCochains.chains_mem_of_generators Y p (W.comap (R.carried l p)) _ z
    intro s
    exact R.carried_mem hs s W (fun v hv hi _ => Submodule.subset_span
      (show generator (R.obj v hv) ∈ range a from ⟨⟨v,hi,hv⟩,rfl⟩))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  refine ⟨c,hc.symm.trans ?_⟩
  unfold chain
  apply Finset.sum_congr rfl
  intro i _
  have he := Int.cast_smul_eq_zsmul ℤ (c i) (a i)
  rw [Int.cast_id] at he
  exact he

end Realizer
end OrderedCarrier

end ANNS.ChapterIII.IntersectionCup
