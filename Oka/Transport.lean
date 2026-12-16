module

public import Oka.Relations

@[expose] public section
/-! Transport of relation generators by translation, linear equivalence and units. -/

noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
set_option maxHeartbeats 800000

namespace HolGerm

theorem linear_tendsto_zero (L : V ≃L[ℂ] W) :
    Tendsto L (𝓝 (0 : V)) (𝓝 (0 : W)) := by
  have h : ContinuousAt L (0 : V) := L.continuous.continuousAt
  simpa only [ContinuousAt, map_zero] using h

def pullLinear (L : V ≃L[ℂ] W) : HolGerm W →+* HolGerm V where
  toFun a := ⟨a.val.compTendsto L (linear_tendsto_zero L), by
    obtain ⟨f, hf, he⟩ := a.property
    refine ⟨f ∘ L, hf.comp_of_eq (L.analyticAt 0) (map_zero L), ?_⟩
    rw [← he]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val + b.val).compTendsto L (linear_tendsto_zero L) =
      a.val.compTendsto L (linear_tendsto_zero L) + b.val.compTendsto L (linear_tendsto_zero L)
    rw [← he, ← hge]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val * b.val).compTendsto L (linear_tendsto_zero L) =
      a.val.compTendsto L (linear_tendsto_zero L) * b.val.compTendsto L (linear_tendsto_zero L)
    rw [← he, ← hge]
    rfl

theorem pullLinear_symm_apply (L : V ≃L[ℂ] W) (a : HolGerm W) :
    pullLinear L.symm (pullLinear L a) = a := by
  apply Subtype.ext
  obtain ⟨f, hf, he⟩ := a.property
  change (a.val.compTendsto L (linear_tendsto_zero L)).compTendsto L.symm
    (linear_tendsto_zero L.symm) = a.val
  rw [← he]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp)

def linearEquiv (L : V ≃L[ℂ] W) : HolGerm W ≃+* HolGerm V where
  toFun := pullLinear L
  invFun := pullLinear L.symm
  left_inv := pullLinear_symm_apply L
  right_inv := pullLinear_symm_apply L.symm
  map_mul' := map_mul _
  map_add' := map_add _

end HolGerm

theorem germAt_comp_linear (L : V ≃L[ℂ] W)
    (f : W → ℂ) (p : V) (hf : AnalyticAt ℂ f (L p)) :
    germAt (fun z => f (L z)) p (hf.comp_of_eq (L.analyticAt p) rfl) =
      HolGerm.linearEquiv L (germAt f (L p) hf) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp only [map_add, Function.comp_def])

variable {ι : Type} [Fintype ι]

theorem RelationGenerators.of_unit_multiple {h : ι → V → ℂ} {p : V}
    (D : RelationGenerators h p) (B : Set (V)) (hV : IsOpen B) (hpV : p ∈ B)
    (f u : ι → V → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) B)
    (hu : ∀ i, AnalyticOnNhd ℂ (u i) B) (hun : ∀ i z, z ∈ B → u i z ≠ 0)
    (he : ∀ i z, z ∈ B → f i z = u i z * h i z) :
    Nonempty (RelationGenerators f p) := by
  let U := D.domain ∩ B
  have hU : IsOpen U := D.isOpen.inter hV
  have hpU : p ∈ U := ⟨D.point_mem, hpV⟩
  have hfU (i : ι) : AnalyticOnNhd ℂ (f i) U := fun z hz => hf i z hz.2
  let G (l : Fin D.count) (i : ι) (z : V) := D.generator l i z / u i z
  have hG (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => (D.generator_analytic l i z hz.1).div (hu i z hz.2) (hun i z hz.2)
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    calc
      (∑ i, f i z * G l i z) = ∑ i, h i z * D.generator l i z := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [G]
        rw [he i z hz.2]
        field_simp [hun i z hz.2]
      _ = 0 := D.relation l z hz.1
  · intro q hq g hg
    let uq (i : ι) := germAt (u i) q (hu i q hq.2)
    let hqg (i : ι) := germAt (h i) q (D.analytic i q hq.1)
    have hfe (i : ι) : germAt (f i) q (hfU i q hq) = uq i * hqg i := by
      exact (germAt_congr (hfU i q hq)
        ((hu i q hq.2).mul (D.analytic i q hq.1))
        (by filter_upwards [hV.mem_nhds hq.2] with z hz; exact he i z hz)).trans
          (germAt_mul _ _ _ _ _)
    have hrel : (∑ i, hqg i * (uq i * g i)) = 0 := by
      calc
        _ = ∑ i, (uq i * hqg i) * g i := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by simpa only [hfe] using hg
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (HolGerm V)).mp
      (D.generates q hq.1 (fun i => uq i * g i) hrel)
    have hcancel (l : Fin D.count) (i : ι) :
        uq i * germAt (G l i) q (hG l i q hq) =
          germAt (D.generator l i) q (D.generator_analytic l i q hq.1) := by
      rw [← germAt_mul]
      apply germAt_congr
      filter_upwards [hU.mem_nhds hq] with z hz
      dsimp [G]
      exact mul_div_cancel₀ _ (hun i z hz.2)
    have heq : g = ∑ l, c l • (fun i => germAt (G l i) q (hG l i q hq)) := by
      funext i
      have hn : uq i ≠ 0 := by
        intro hz
        have hv := congrArg HolGerm.value hz
        exact hun i q hq.2 (by simpa only [uq, germAt_value, map_zero] using hv)
      apply mul_left_cancel₀ hn
      have hh := (congrFun hc i).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
      rw [hh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [← hcancel l i]
      ring
    let K := Submodule.span (HolGerm V)
      (range (fun l i => germAt (G l i) q (hG l i q hq)))
    rw [heq]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

theorem RelationGenerators.of_linear {f : ι → W → ℂ}
    (L : V ≃L[ℂ] W) {p : V}
    (D : RelationGenerators (fun i z => f i (L z)) p) :
    Nonempty (RelationGenerators f (L p)) := by
  let U := L.symm ⁻¹' D.domain
  have hU : IsOpen U := D.isOpen.preimage L.symm.continuous
  have hpU : L p ∈ U := by simpa only [U, mem_preimage, L.symm_apply_apply] using D.point_mem
  have hfU (i : ι) : AnalyticOnNhd ℂ (f i) U := by
    intro z hz
    have ha := (D.analytic i (L.symm z) hz).comp_of_eq (L.symm.analyticAt z) rfl
    simpa only [Function.comp_def, L.apply_symm_apply] using ha
  let G (l : Fin D.count) (i : ι) (z : W) := D.generator l i (L.symm z)
  have hG (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => (D.generator_analytic l i (L.symm z) hz).comp_of_eq (L.symm.analyticAt z) rfl
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    simpa only [L.apply_symm_apply] using D.relation l (L.symm z) hz
  · intro q hq g hg
    let e := HolGerm.linearEquiv L
    let r := L.symm q
    have hfe (i : ι) : germAt (fun z => f i (L z)) r (D.analytic i r hq) =
        e (germAt (f i) q (hfU i q hq)) := by
      simpa only [r, L.apply_symm_apply] using
        germAt_comp_linear L (f i) (L.symm q) (by simpa using hfU i q hq)
    have hrel : (∑ i, germAt (fun z => f i (L z)) r (D.analytic i r hq) * e (g i)) = 0 := by
      rw [show (∑ i, germAt (fun z => f i (L z)) r (D.analytic i r hq) * e (g i)) =
        e (∑ i, germAt (f i) q (hfU i q hq) * g i) by simp only [map_sum, map_mul, hfe],
        hg, map_zero]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (HolGerm V)).mp
      (D.generates r hq (fun i => e (g i)) hrel)
    have hGe (l : Fin D.count) (i : ι) : germAt (G l i) q (hG l i q hq) =
        e.symm (germAt (D.generator l i) r (D.generator_analytic l i r hq)) :=
      germAt_comp_linear L.symm (D.generator l i) q (D.generator_analytic l i r hq)
    have heq : g = ∑ l, e.symm (c l) • (fun i => germAt (G l i) q (hG l i q hq)) := by
      funext i
      have hh := congrArg e.symm ((congrFun hc i).symm)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        e.symm_apply_apply, ← hGe] at hh
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
    let K := Submodule.span (HolGerm W)
      (range (fun l i => germAt (G l i) q (hG l i q hq)))
    rw [heq]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

theorem germAt_comp_add (b : V) (f : V → ℂ) (p : V)
    (hf : AnalyticAt ℂ f (p + b)) :
    germAt (fun z => f (z + b)) p
      (hf.comp_of_eq (analyticAt_id.add analyticAt_const) rfl) = germAt f (p + b) hf := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp only [add_assoc])

theorem RelationGenerators.of_translation {f : ι → V → ℂ}
    (b : V) {p : V} (D : RelationGenerators (fun i z => f i (z + b)) p) :
    Nonempty (RelationGenerators f (p + b)) := by
  let U := (fun z => z + -b) ⁻¹' D.domain
  have hU : IsOpen U := D.isOpen.preimage (continuous_id.add continuous_const)
  have hpU : p + b ∈ U := by simpa only [U, mem_preimage, add_neg_cancel_right] using D.point_mem
  have hfU (i : ι) : AnalyticOnNhd ℂ (f i) U := by
    intro z hz
    have hh := (D.analytic i (z + -b) hz).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    simpa only [Function.comp_def, Pi.add_apply, id_eq, neg_add_cancel_right] using hh
  let G (l : Fin D.count) (i : ι) (z : V) := D.generator l i (z + -b)
  have hG (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => (D.generator_analytic l i (z + -b) hz).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    simpa only [neg_add_cancel_right] using D.relation l (z + -b) hz
  · intro q hq g hg
    let r := q + -b
    have hfe (i : ι) : germAt (fun z => f i (z + b)) r (D.analytic i r hq) =
        germAt (f i) q (hfU i q hq) := by
      simpa only [r, neg_add_cancel_right] using
        germAt_comp_add b (f i) (q + -b) (by simpa only [neg_add_cancel_right] using hfU i q hq)
    have hrel : (∑ i, germAt (fun z => f i (z + b)) r (D.analytic i r hq) * g i) = 0 := by
      simpa only [hfe] using hg
    have hGe (l : Fin D.count) (i : ι) : germAt (G l i) q (hG l i q hq) =
        germAt (D.generator l i) r (D.generator_analytic l i r hq) :=
      germAt_comp_add (-b) (D.generator l i) q (D.generator_analytic l i r hq)
    simpa only [hGe] using D.generates r hq g hrel

theorem Relations.transport (L : V ≃L[ℂ] W) (h : Relations V) : Relations W := by
  intro ι _ f p hf
  obtain ⟨D⟩ := h (fun i z => f i (L z)) (L.symm p)
    (fun i => (hf i).comp_of_eq (L.analyticAt _) (L.apply_symm_apply p))
  simpa only [L.apply_symm_apply] using D.of_linear L

end Oka
