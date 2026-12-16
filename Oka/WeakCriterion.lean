module

public import Oka.WeakSheaf
public import Oka.ChartCriterion
public import Oka.GeneratedKernel

/-! Uniform generation and pointwise tests on S give coherence of the actual module sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
variable (E)
open AnalyticSheaf SiteSections
variable (D : Opens X) (S : Set X)

variable (h : ∀ p ∈ D, ChartCriterion E S p)
local notation "𝒪" => structureSheaf (E := E) D
local notation "M" => weakSheaf E D S

include h in
theorem weak_isFiniteType : (M).IsFiniteType := by
  apply isFiniteType_of_generators
  intro p
  have hp := h _ p.property
  obtain ⟨I,fi,G,hG,hgen⟩ := hp.1
  have hGa := Filter.eventually_all.mpr (fun i => (hG i).near)
  obtain ⟨L,hLsub,hL,hpL⟩ := mem_nhds_iff.mp (hGa.and hgen)
  let U : Opens D := ⟨Subtype.val ⁻¹' L, hL.preimage continuous_subtypeVal⟩
  let s (i : I) : (M).val.obj (op U) := ofFunction E D S U (G i) (fun x => (hLsub x.property).1 i)
  suffices hspan : ∀ (W : Over U) (t : (M).val.obj (op W.left)) (p : D), p ∈ W.left →
      ∃ (T : Over U) (j : T ⟶ W), p ∈ T.left ∧
        res (M) j.left t ∈ Submodule.span ((𝒪).obj.obj (op T.left))
          (Set.range (fun i => res (M) T.hom (s i))) from
    ⟨U,hpL,generatingSections_over_of_locally_span (M) U s hspan,
      { finite := inferInstanceAs (Finite I) }⟩
  intro W t q hq
  obtain ⟨f,he,hf⟩ := exists_function E D S W.left t
  obtain ⟨c,hc,hce⟩ := (hLsub (W.hom.le hq)).2 f (hf ⟨q,hq⟩)
  have ha := Filter.eventually_all.mpr (fun i => (hc i).eventually_nhds)
  have hloc := hce
  obtain ⟨N,hNsub,hN,hqN⟩ := mem_nhds_iff.mp (ha.and hloc)
  let Topen : Opens D := W.left ⊓ ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtypeVal⟩
  let T : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.hom.le))
  let j : T ⟶ W := Over.homMk (homOfLE inf_le_left)
  let a (i : I) : Section (E := E) D univ Topen := sectionOfNear D Topen (c i) (by
    rintro _ ⟨r,hr,rfl⟩
    exact (hNsub hr.2).1 i)
  refine ⟨T,j,⟨hq,hqN⟩,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨a,?_⟩
  apply value_ext E D S
  intro r z
  rw [map_sum,value_res,he]
  have hv (i : I) : value E D S r z (a i • res (M) T.hom (s i)) =
      c i r.val * G i r.val := rfl
  simp only [hv]
  exact ((hNsub r.property.2).2 z.down).symm

include h in
theorem weak_kernel (U : Opens D) (n : ℕ)
    (φ : SheafOfModules.free (R := (𝒪).over U) (Fin n) ⟶ (M).over U) :
    (kernel φ).IsFiniteType := by
  choose f hf hreg using fun i => exists_function E D S U
    (φ.val.app (op (sliceTop U)) (freeBasisSection ((𝒪).over U) (sliceTop U) i))
  apply kernel_of_chart_generated D U φ (fun z v => z ∈ S → FiniteMap.LinearTest f z v)
  · intro W x
    have hφ (r : W.left) (z : PLift (r.val.val ∈ S)) :
        value E D S r z (φ.val.app (op W) x) =
          ∑ i, f i r.val * sectionValue r (freeCoordinate ((𝒪).over U) W i x) := by
      rw [freeHom_apply ((𝒪).over U)]
      change value E D S r z (∑ i, freeCoordinate ((𝒪).over U) W i x •
        (show (M).val.obj (op W.left) from
          φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he := freeHom_basis_res ((𝒪).over U) ((M).over U) φ
        (Over.homMk W.hom : W ⟶ sliceTop U) i
      rw [value_smul, ← he]
      rw [mul_comm]
      exact congrArg (· * sectionValue r (freeCoordinate ((𝒪).over U) W i x))
        (hf i ⟨r.val, W.hom.le r.property⟩ z)
    constructor
    · intro he r hz
      exact (hφ r ⟨hz⟩).symm.trans (by rw [he]; rfl)
    · intro he
      apply value_ext E D S
      intro r z
      exact (hφ r z).trans (he r z.down)
  · intro p
    exact ((h _ p.val.property).2 f (fun i => hreg i p))

include h in
theorem weakSheaf_coherent : Coherent (𝒪) (M) :=
  ⟨weak_isFiniteType E D S h, weak_kernel E D S h⟩

end Oka.Third
