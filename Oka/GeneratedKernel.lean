module

public import Oka.OpenGeneration
public import Oka.ChartTests

/-! Pointwise kernel conditions with uniform analytic generators give finite-type kernels. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.SiteSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Second
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable (D : Opens X) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
variable {M : SheafOfModules ((structureSheaf (E := E) D).over U)}

theorem kernel_of_chart_generated (φ : SheafOfModules.free (R := ((structureSheaf (E := E) D).over U)) I ⟶ M)
    (A : X → (I → ℂ) → Prop)
    (he : ∀ (W : Over U) (x : (SheafOfModules.free (R := ((structureSheaf (E := E) D).over U)) I).val.obj (op W)),
      φ.val.app (op W) x = 0 ↔
        ∀ r : W.left, A r.val (fun i => sectionValue r (freeCoordinate ((structureSheaf (E := E) D).over U) W i x)))
    (hg : ∀ p : U, ChartGenerated E p.val.val A) : (kernel φ).IsFiniteType := by
  apply isFiniteType_over_of_generators
  intro p hp
  obtain ⟨m,G,hG,hz,hgen⟩ := hg ⟨p,hp⟩
  have hGa := Filter.eventually_all.mpr (fun l => Filter.eventually_all.mpr
    (fun i => (hG l i).eventually_nhds))
  obtain ⟨S,hSsub,hS,hpS⟩ := mem_nhds_iff.mp (hGa.and (hz.and hgen))
  let V : Opens D := U ⊓ ⟨Subtype.val ⁻¹' S,hS.preimage continuous_subtypeVal⟩
  let L : Over U := Over.mk (homOfLE (show V ≤ U from inf_le_left))
  let b (l : Fin m) (i : I) : Section (E := E) D univ V := sectionOfNear D V (G l i) (by
    rintro _ ⟨r,hr,rfl⟩
    exact (hSsub hr.2).1 l i)
  have hφ (l : Fin m) : φ.val.app (op L) (freeVector ((structureSheaf (E := E) D).over U) L (b l)) = 0 := by
    apply (he L _).mpr
    intro r
    simp only [freeCoordinate_vector]
    have e : combine G r.val.val (fun j => if l = j then 1 else 0) = fun i => G l i r.val.val := by
      funext i
      simp [combine]
    have h := (hSsub r.property.2).2.1 (fun j => if l = j then 1 else 0)
    rw [e] at h
    exact h
  choose s hs using fun l => exists_kernelSection φ L (freeVector ((structureSheaf (E := E) D).over U) L (b l)) (hφ l)
  suffices hspan : ∀ (W : Over L) (t : (kernel φ).val.obj (op W.left)) (q : D), q ∈ W.left.left →
      ∃ (T : Over L) (j : T ⟶ W), q ∈ T.left.left ∧
        res (kernel φ) j.left t ∈ Submodule.span ((((structureSheaf (E := E) D).over U)).obj.obj (op T.left))
          (Set.range (fun i => res (kernel φ) T.hom (s i))) from
    ⟨L,⟨hp,hpS⟩,overGeneratingSections_of_locally_span (kernel φ) L s hspan,
      { finite := inferInstanceAs (Finite (Fin m)) }⟩
  intro W t q hq
  let x := kernelInclusion φ W.left t
  let g (i : I) := functionOfSection D W.left.left (freeCoordinate ((structureSheaf (E := E) D).over U) W.left i x)
  have ha (i) : HolNear E (g i) q.val := holNear_section D W.left.left _ _ ⟨q,hq,rfl⟩
  have hrel : ∀ᶠ z in 𝓝 q.val, A z (fun i => g i z) := by
    filter_upwards [(ambientOpen D W.left.left).isOpen.mem_nhds ⟨q,hq,rfl⟩] with z hz
    obtain ⟨r, hr, rfl⟩ := hz
    have hgv (i : I) : g i r.val = sectionValue ⟨r, hr⟩ (freeCoordinate ((structureSheaf (E := E) D).over U) W.left i x) :=
      functionOfSection_value D W.left.left _ ⟨r, hr⟩
    simp only [hgv]
    exact (he W.left x).mp (kernelInclusion_condition φ W.left t) ⟨r,hr⟩
  obtain ⟨c,hc,hec⟩ := (hSsub (W.hom.left.le hq).2).2.2 g ha hrel
  have hca := Filter.eventually_all.mpr (fun l => (hc l).eventually_nhds)
  obtain ⟨N,hNsub,hN,hqN⟩ := mem_nhds_iff.mp (hca.and hec)
  let Topen : Opens D := W.left.left ⊓ ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtypeVal⟩
  let Tbase : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.left.hom.le))
  let T : Over L := Over.mk (Over.homMk (homOfLE (show Topen ≤ L.left from
    inf_le_left.trans W.hom.left.le)) : Tbase ⟶ L)
  let j : T ⟶ W := Over.homMk (Over.homMk (homOfLE inf_le_left))
  let cs (l : Fin m) : Section (E := E) D univ Topen := sectionOfNear D Topen (c l) (by
    rintro _ ⟨r,hr,rfl⟩
    exact (hNsub hr.2).1 l)
  refine ⟨T,j,⟨hq,hqN⟩,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨cs, ?_⟩
  apply kernelInclusion_injective φ T.left
  rw [map_sum]
  apply free_section_ext ((structureSheaf (E := E) D).over U) T.left
  intro i
  change (freeProjection ((structureSheaf (E := E) D).over U) i).val.app (op T.left) _ = _
  rw [map_sum]
  apply section_ext_value (U := Topen)
  intro r
  rw [map_sum]
  have hterm (l : Fin m) :
      sectionValue r ((freeProjection ((structureSheaf (E := E) D).over U) i).val.app (op T.left)
        (kernelInclusion φ T.left
          (cs l • res (kernel φ) T.hom (s l)))) =
        c l r.val * G l i r.val := by
    rw [map_smul, map_smul, kernelInclusion_res, hs]
    change sectionValue r (cs l *
      (show Section (E := E) D univ Topen from
        freeCoordinate ((structureSheaf (E := E) D).over U) T.left i
          (res (SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I)
            T.hom (freeVector ((structureSheaf (E := E) D).over U) L (b l))))) = _
    rw [map_mul, freeCoordinate_res]
    change c l r.val * sectionValue r (((structureSheaf (E := E) D).over U).obj.map T.hom.op
      (freeCoordinate ((structureSheaf (E := E) D).over U) L i
        (freeVector ((structureSheaf (E := E) D).over U) _ _))) = _
    rw [freeCoordinate_vector]
    rfl
  simp only [hterm]
  rw [kernelInclusion_res]
  change _ = sectionValue r (freeCoordinate ((structureSheaf (E := E) D).over U) T.left i
    (res (SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I) j.left x))
  rw [freeCoordinate_res]
  have hv : sectionValue r (((structureSheaf (E := E) D).over U).obj.map j.left.op
      (freeCoordinate ((structureSheaf (E := E) D).over U) W.left i x)) = g i r.val := by
    exact (functionOfSection_value D W.left.left _ ⟨r.val, r.property.1⟩).symm
  rw [hv]
  exact ((hNsub r.property.2).2 i).symm

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (D : Opens E) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
variable {M : SheafOfModules ((structureSheaf (E := E) D).over U)}

theorem kernel_of_generated (φ : SheafOfModules.free (R := ((structureSheaf (E := E) D).over U)) I ⟶ M)
    (A : E → (I → ℂ) → Prop)
    (he : ∀ (W : Over U) (x : (SheafOfModules.free (R := ((structureSheaf (E := E) D).over U)) I).val.obj (op W)),
      φ.val.app (op W) x = 0 ↔
        ∀ r : W.left, A r.val (fun i => sectionValue r (freeCoordinate ((structureSheaf (E := E) D).over U) W i x)))
    (hg : ∀ p : U, Generated p.val.val A) : (kernel φ).IsFiniteType := by
  exact kernel_of_chart_generated D U φ A he (fun p => chartGenerated_of_generated (hg p))

end
end Oka.SiteSections
