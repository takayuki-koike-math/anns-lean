module

public import ANNS.ChapterIII.PrincipalResolution
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Algebra.Group.Basic

/-! # ANNS III.2.57. No resolution assumption in dimensions zero and one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

theorem translated_normal {F : H n → ℂ} (a : H n)
    (p : Fin n → ℕ) {u : H n → ℂ} (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 0, F (z + a) = u z * Monomial.value p z) : ResolvedAt F a := by
  let π := (Homeomorph.Set.univ (H n)).symm
  refine ⟨⊤,trivial,TopCat.of (H n),π,π.isProperMap,fun y _ ↦ π.surjective y,?_⟩
  intro x hx
  change x = a at hx
  subst x
  exact ⟨n,(Homeomorph.subRight a).toOpenPartialHomeomorph,mem_univ a,sub_self a,
    show AnalyticAt ℂ (fun z ↦ z + a) (0 : H n) from analyticAt_id.add analyticAt_const,
    p,u,hu,hn,he⟩

theorem resolution_one : PrincipalResolution 1 := by
  intro F a hf _ hn
  let L : ℂ →L[ℂ] H 1 := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  let v := fun z ↦ L z + a
  have hv : AnalyticAt ℂ v 0 := (L.analyticAt _).add analyticAt_const
  have he : v 0 = a := by simp [v]
  let g := F ∘ v
  have hg : AnalyticAt ℂ g 0 :=
    AnalyticAt.comp (f := v) (by rw [he]; exact hf) hv
  let q := (ContinuousLinearMap.proj 0 : H 1 →L[ℂ] ℂ)
  have hq (z : H 1) : v (q z) = z + a := by
    change L (q z) + a = _
    congr 1
    ext i
    fin_cases i
    rfl
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa using q.continuous.tendsto 0
  have hne : ¬ ∀ᶠ x in 𝓝 0, g x = 0 := by
    intro h
    apply hn
    have hh : Tendsto (fun z ↦ z - a) (𝓝 a) (𝓝 (0 : H 1)) := by
      simpa using (tendsto_id (x := 𝓝 a)).sub (tendsto_const_nhds (x := a))
    filter_upwards [(ht.comp hh).eventually h] with z hz
    change F (v (q (z - a))) = 0 at hz
    rwa [hq,sub_add_cancel] at hz
  obtain ⟨k,u,hu,hu',h⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  apply translated_normal a (fun _ ↦ k) (u := u ∘ q)
  · exact AnalyticAt.comp (f := q) (by rw [map_zero]; exact hu) (q.analyticAt _)
  · simpa using hu'
  filter_upwards [ht.eventually h] with z hz
  change F (v (q z)) = _ at hz
  rw [hq,sub_zero,smul_eq_mul,mul_comm] at hz
  simpa [Monomial.value, q] using hz

theorem low_dimension (h : n ≤ 1) : PrincipalResolution n := by
  interval_cases n
  · intro F a _ hz hn
    exact (hn (Eventually.of_forall fun z ↦ (congrArg F (Subsingleton.elim z a)).trans hz)).elim
  exact resolution_one

end ANNS.ChapterIII.Gradient
