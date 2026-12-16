module

public import Oka.SubsetKernel
public import Oka.ChartCriterion

/-! A coherence criterion for sheaves of functions on the subspace Z. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Intrinsic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
open AnalyticSheaf SiteSections Third
variable (E) (Z S : Set X)

variable (k : S ⊆ Z) (h : ∀ p ∈ Z, ChartCriterion E S p)
local notation "𝒪" => structureOn E Z
local notation "M" => along E Z S k

include h in
theorem weak_isFiniteType : (M).IsFiniteType := by
  apply isFiniteType_of_generators
  intro p
  have hp := h _ p.property
  obtain ⟨I,fi,G,hG,hgen⟩ := hp.1
  have hGa := Filter.eventually_all.mpr (fun i => (hG i).near)
  obtain ⟨L,hLsub,hL,hpL⟩ := mem_nhds_iff.mp (hGa.and hgen)
  let U : Opens Z := ⟨Subtype.val ⁻¹' L, hL.preimage continuous_subtypeVal⟩
  let s (i : I) : (M).val.obj (op U) := makeSection E Z S U (G i) (fun x => (hLsub x.property).1 i)
  suffices hspan : ∀ (W : Over U) (t : (M).val.obj (op W.left)) (p : Z), p ∈ W.left →
      ∃ (T : Over U) (j : T ⟶ W), p ∈ T.left ∧
        res (M) j.left t ∈ Submodule.span ((𝒪).obj.obj (op T.left))
          (Set.range (fun i => res (M) T.hom (s i))) from
    ⟨U,hpL,generatingSections_over_of_locally_span (M) U s hspan,
      { finite := inferInstanceAs (Finite I) }⟩
  intro W t q hq
  obtain ⟨f,he,hf⟩ := along_rep E Z S k W.left t
  obtain ⟨c,hc,hce⟩ := (hLsub (W.hom.le hq)).2 f (hf ⟨q,hq⟩)
  have ha := Filter.eventually_all.mpr (fun i => (hc i).eventually_nhds)
  have hloc := hce
  obtain ⟨N,hNsub,hN,hqN⟩ := mem_nhds_iff.mp (ha.and hloc)
  let Topen : Opens Z := W.left ⊓ ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtypeVal⟩
  let T : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.hom.le))
  let j : T ⟶ W := Over.homMk (homOfLE inf_le_left)
  let a (i : I) : WeakSection E Z Z Topen := scalar E Z Topen (c i) (fun r => (hNsub r.property.2).1 i)
  refine ⟨T,j,⟨hq,hqN⟩,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨a,?_⟩
  apply eval_ext E Z S k
  intro r z
  rw [map_sum,eval_res,he]
  have hv (i : I) : evalAt E Z S k r z (a i • res (M) T.hom (s i)) =
      c i r.val * G i r.val := rfl
  simp only [hv]
  exact ((hNsub r.property.2).2 z.down).symm

include h in
theorem weak_kernel (U : Opens Z) (n : ℕ)
    (φ : SheafOfModules.free (R := (𝒪).over U) (Fin n) ⟶ (M).over U) :
    (kernel φ).IsFiniteType := by
  choose f hf hreg using fun i => along_rep E Z S k U
    (φ.val.app (op (sliceTop U)) (freeBasisSection ((𝒪).over U) (sliceTop U) i))
  apply kernel_on_subset E Z U φ (fun z v => z ∈ S → FiniteMap.LinearTest f z v)
    (fun _ hn _ hs => (hn (k hs)).elim)
  · intro W x
    have hφ (r : W.left) (z : PLift (r.val.val ∈ S)) :
        evalAt E Z S k r z (φ.val.app (op W) x) =
          ∑ i, f i r.val * scalarValue E Z r (freeCoordinate ((𝒪).over U) W i x) := by
      rw [freeHom_apply ((𝒪).over U)]
      change evalAt E Z S k r z (∑ i, freeCoordinate ((𝒪).over U) W i x •
        (show (M).val.obj (op W.left) from
          φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he := freeHom_basis_res ((𝒪).over U) ((M).over U) φ
        (Over.homMk W.hom : W ⟶ sliceTop U) i
      rw [eval_smul, ← he]
      rw [mul_comm]
      exact congrArg (· * scalarValue E Z r (freeCoordinate ((𝒪).over U) W i x))
        (hf i ⟨r.val, W.hom.le r.property⟩ z)
    constructor
    · intro he r hz
      exact (hφ r ⟨hz⟩).symm.trans (by rw [he]; rfl)
    · intro he
      apply eval_ext E Z S k
      intro r z
      exact (hφ r z).trans (he r z.down)
  · intro p
    exact ((h _ p.val.property).2 f (fun i => hreg i p))

include h in
theorem weakSheaf_coherent : Coherent (𝒪) (M) :=
  ⟨weak_isFiniteType E Z S k h, weak_kernel E Z S k h⟩

end Oka.Intrinsic
