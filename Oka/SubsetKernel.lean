module

public import Oka.SubsetModule

/-! Finite relations over the structure sheaf of an analytic subset, using local ambient lifts of its scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Intrinsic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
open AnalyticSheaf SiteSections Third
variable (E) (Z S : Set X)

open Second
local notation "𝒪" => structureOn E Z
variable (U : Opens Z) {I : Type} [Fintype I] [DecidableEq I]

theorem kernel_on_subset {M : SheafOfModules ((structureOn E Z).over U)}
    (φ : SheafOfModules.free (R := ((𝒪).over U)) I ⟶ M)
    (A : X → (I → ℂ) → Prop) (off : ∀ z, z ∉ Z → ∀ v, A z v)
    (he : ∀ (W : Over U) (x : (SheafOfModules.free (R := ((𝒪).over U)) I).val.obj (op W)),
      φ.val.app (op W) x = 0 ↔
        ∀ r : W.left, A r.val (fun i => scalarValue E Z r (freeCoordinate ((𝒪).over U) W i x)))
    (hg : ∀ p : U, ChartGenerated E p.val.val A) : (kernel φ).IsFiniteType := by
  apply isFiniteType_over_of_generators
  intro p hp
  obtain ⟨m,G,hG,hz,hgen⟩ := hg ⟨p,hp⟩
  have hGa := Filter.eventually_all.mpr (fun l => Filter.eventually_all.mpr
    (fun i => (hG l i).eventually_nhds))
  obtain ⟨S,hSsub,hS,hpS⟩ := mem_nhds_iff.mp (hGa.and (hz.and hgen))
  let V : Opens Z := U ⊓ ⟨Subtype.val ⁻¹' S,hS.preimage continuous_subtypeVal⟩
  let L : Over U := Over.mk (homOfLE (show V ≤ U from inf_le_left))
  let b (l : Fin m) (i : I) : WeakSection E Z Z V := scalar E Z V (G l i)
    (fun r => (hSsub r.property.2).1 l i)
  have hφ (l : Fin m) : φ.val.app (op L) (freeVector ((𝒪).over U) L (b l)) = 0 := by
    apply (he L _).mpr
    intro r
    simp only [freeCoordinate_vector]
    have e : combine G r.val.val (fun j => if l = j then 1 else 0) = fun i => G l i r.val.val := by
      funext i
      simp [combine]
    have h := (hSsub r.property.2).2.1 (fun j => if l = j then 1 else 0)
    rw [e] at h
    exact h
  choose s hs using fun l => exists_kernelSection φ L (freeVector ((𝒪).over U) L (b l)) (hφ l)
  have hfin : Finite (Fin m) := inferInstance
  suffices hspan : ∀ (W : Over L) (t : (kernel φ).val.obj (op W.left)) (q : Z), q ∈ W.left.left →
      ∃ (T : Over L) (j : T ⟶ W), q ∈ T.left.left ∧
        res (kernel φ) j.left t ∈ Submodule.span ((((𝒪).over U)).obj.obj (op T.left))
          (Set.range (fun i => res (kernel φ) T.hom (s i))) from
    ⟨L,⟨hp,hpS⟩,overGeneratingSections_of_locally_span (kernel φ) L s hspan,
      { finite := hfin }⟩
  intro W t q hq
  let x := kernelInclusion φ W.left t
  let b' (i : I) : WeakSection E Z Z W.left.left := freeCoordinate ((𝒪).over U) W.left i x
  choose g ha hag using fun (i : I) => scalar_lift E Z (U := W.left.left) (b' i) q hq
  have hge := Filter.eventually_all.mpr hag
  have hrel : ∀ᶠ z in 𝓝 q.val, A z (fun i => g i z) := by
    filter_upwards [relative_near hq,hge] with z hz hgg
    by_cases ha' : z ∈ Z
    · let r : W.left.left := ⟨⟨z,ha'⟩,hz ha'⟩
      have hgv (i : I) : g i z = scalarValue E Z r (b' i) := hgg i r rfl
      simp only [hgv]
      exact (he W.left x).mp (kernelInclusion_condition φ W.left t) r
    · exact off z ha' _
  obtain ⟨c,hc,hec⟩ := (hSsub (W.hom.left.le hq).2).2.2 g ha hrel
  have hca := Filter.eventually_all.mpr (fun l => (hc l).eventually_nhds)
  obtain ⟨N,hNsub,hN,hqN⟩ := mem_nhds_iff.mp (hca.and (hec.and hge))
  let Topen : Opens Z := W.left.left ⊓ ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtypeVal⟩
  let Tbase : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.left.hom.le))
  let T : Over L := Over.mk (Over.homMk (homOfLE (show Topen ≤ L.left from
    inf_le_left.trans W.hom.left.le)) : Tbase ⟶ L)
  let j : T ⟶ W := Over.homMk (Over.homMk (homOfLE inf_le_left))
  let cs (l : Fin m) : WeakSection E Z Z Topen := scalar E Z Topen (c l)
    (fun r => (hNsub r.property.2).1 l)
  refine ⟨T,j,⟨hq,hqN⟩,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨cs, ?_⟩
  apply kernelInclusion_injective φ T.left
  rw [map_sum]
  apply free_section_ext ((𝒪).over U) T.left
  intro i
  change (freeProjection ((𝒪).over U) i).val.app (op T.left) _ = _
  rw [map_sum]
  apply scalar_ext E Z (U := Topen)
  intro r
  rw [map_sum]
  have hterm (l : Fin m) :
      scalarValue E Z r ((freeProjection ((𝒪).over U) i).val.app (op T.left)
        (kernelInclusion φ T.left
          (cs l • res (kernel φ) T.hom (s l)))) =
        c l r.val * G l i r.val := by
    rw [map_smul, map_smul, kernelInclusion_res, hs]
    change scalarValue E Z r (cs l *
      (show WeakSection E Z Z Topen from
        freeCoordinate ((𝒪).over U) T.left i
          (res (SheafOfModules.free (R := (𝒪).over U) I)
            T.hom (freeVector ((𝒪).over U) L (b l))))) = _
    rw [map_mul, freeCoordinate_res]
    change c l r.val * scalarValue E Z r (((𝒪).over U).obj.map T.hom.op
      (freeCoordinate ((𝒪).over U) L i
        (freeVector ((𝒪).over U) _ _))) = _
    rw [freeCoordinate_vector]
    rfl
  simp only [hterm]
  rw [kernelInclusion_res]
  change _ = scalarValue E Z r (freeCoordinate ((𝒪).over U) T.left i
    (res (SheafOfModules.free (R := (𝒪).over U) I) j.left x))
  rw [freeCoordinate_res]
  have hv : scalarValue E Z r (((𝒪).over U).obj.map j.left.op
      (freeCoordinate ((𝒪).over U) W.left i x)) = g i r.val := by
    exact ((hNsub r.property.2).2.2 i ⟨r.val,r.property.1⟩ rfl).symm
  rw [hv]
  exact ((hNsub r.property.2).2.1 i).symm

end Oka.Intrinsic
