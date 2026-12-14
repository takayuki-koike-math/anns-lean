module

public import ANNS.ChapterI.WhitneyRetraction

/-! # The endpoint-preserving smoothing step of ANNS I.8.13

An actual continuous homotopy extends to all real times by clamping. The affine
interpolation of its two smooth endpoint maps supplies a smooth ambient extension
on the two end slices. Relative Whitney approximation and a given smooth
neighborhood retraction then produce a smooth homotopy on all of `R × M`.
The construction of such a retraction for arbitrary targets remains separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open Filter
open scoped ContDiff Topology Manifold

namespace ANNS.SmoothHomotopy

variable {E F G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace G N]

/-- A genuine homotopy between smooth maps can be smoothed, with both endpoints
fixed, when the target is supplied with a smooth neighborhood retraction. -/
theorem exists_smooth_of_retraction
    (i : N → F) (hi : Continuous i) (r : F → N)
    {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ r U)
    (hiU : ∀ y,i y ∈ U) (hri : ∀ y,r (i y)=y)
    {f g : C(M,N)}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (i ∘ f))
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (i ∘ g))
    (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × M → N,
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,G) ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  let : IsManifold 𝓘(ℝ,ℝ × E) ∞ (ℝ × M) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ M
  let h : C(ℝ × M,N) := H.extend.uncurry
  let S : Set (ℝ × M) := {z | z.1=0 ∨ z.1=1}
  have hS : IsClosed S :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)
  let a : ℝ × M → F := fun z ↦ (1-z.1) • i (f z.2)+z.1 • i (g z.2)
  have ha : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ a :=
    ((contMDiff_const.sub contMDiff_fst).smul (hf.comp contMDiff_snd)).add
      (contMDiff_fst.smul (hg.comp contMDiff_snd))
  have he : EqOn a (i ∘ h) S := by
    intro z hz
    rcases hz with hz | hz
    · change (1-z.1) • i (f z.2)+z.1 • i (g z.2)=i (H.extend z.1 z.2)
      rw [hz,H.extend_zero]
      simp
    · change (1-z.1) • i (f z.2)+z.1 • i (g z.2)=i (H.extend z.1 z.2)
      rw [hz,H.extend_one]
      simp
  obtain ⟨K,hK,hKe,_⟩ := WhitneyRetraction.exists_relative_smooth_map
    (E := ℝ × E) i hi r hU hr hiU hri h.continuous hS
    (fun x _ ↦ ⟨univ,univ_mem,a,ha.contMDiffOn,he.mono inter_subset_right⟩)
  refine ⟨K,hK,?_,?_⟩
  · intro x
    have hx := hKe (x := (0,x)) (Or.inl rfl)
    change K (0,x)=H.extend 0 x at hx
    rwa [H.extend_zero] at hx
  · intro x
    have hx := hKe (x := (1,x)) (Or.inr rfl)
    change K (1,x)=H.extend 1 x at hx
    rwa [H.extend_one] at hx

/-- Extend a map into a nonempty open set, using a default value outside it.
The extension is smooth on the open set and is its identity there. -/
theorem exists_open_projection (U : TopologicalSpace.Opens F) (y₀ : U) :
    ∃ r : F → U,ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ r U ∧ ∀ y : U,r y.val=y := by
  classical
  let r : F → U := fun z ↦ if hz : z ∈ U then ⟨z,hz⟩ else y₀
  have hri (y : U) : r y.val=y := by
    dsimp only [r]
    rw [dite_eq_left y.property]
  have he : EqOn (Subtype.val ∘ r) id U := by
    intro z hz
    change z ∈ U at hz
    change (r z).val=z
    dsimp only [r]
    rw [dite_eq_left hz]
  have hr : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ r U := by
    intro z hz
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U r U z).mp
    exact (contMDiffOn_id.congr he) z hz
  exact ⟨r,hr,hri⟩

/-- I.8.13 for an actual open subset of a normed space; no retraction is assumed. -/
theorem exists_smooth_openTarget (U : TopologicalSpace.Opens F) (y₀ : U)
    {f g : C(M,U)}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g)
    (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × M → U,
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) := by
  obtain ⟨r,hr,hri⟩ := exists_open_projection U y₀
  exact exists_smooth_of_retraction (E := E) Subtype.val continuous_subtypeVal r
    U.isOpen hr (fun y ↦ y.property) hri
    (contMDiff_subtypeVal.comp hf) (contMDiff_subtypeVal.comp hg) H

/-- A retraction whose domain is the actual open neighborhood suffices.
No global extension of the smooth retraction is required as input. -/
theorem exists_smooth_of_open_retraction (U : TopologicalSpace.Opens F)
    (i : N → U) (hi : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ i)
    (r : U → N) (hr : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ r)
    (hri : ∀ y,r (i y)=y) (y₀ : N)
    {f g : C(M,N)}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ g)
    (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × M → N,
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,G) ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) := by
  obtain ⟨p,hp,hpi⟩ := exists_open_projection U (i y₀)
  exact exists_smooth_of_retraction (E := E) (Subtype.val ∘ i)
    (continuous_subtypeVal.comp hi.continuous) (r ∘ p) U.isOpen
    (hr.comp_contMDiffOn hp) (fun y ↦ (i y).property)
    (fun y ↦ by change r (p (i y).val)=y; rw [hpi,hri])
    (contMDiff_subtypeVal.comp (hi.comp hf))
    (contMDiff_subtypeVal.comp (hi.comp hg)) H

end ANNS.SmoothHomotopy
