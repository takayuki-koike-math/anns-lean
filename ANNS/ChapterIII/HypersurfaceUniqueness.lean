module

public import ANNS.ChapterIII.LeviLeaves
public import ANNS.ChapterIII.ConnectedComplement

/-! # ANNS III.2.189. A proper analytic subset cannot contain a real hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.LeviLeaf

open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry AnalyticGeometry.Components
open ComplexTangent Hypersurface Defining Set Filter
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {M : Set X}
    {R : LocRingSpC} {P B : Set R.space}

theorem sign_on_dense {S U : Set X} {g : X → ℝ} (c : IsPreconnected S)
    (s : S ⊆ U) (b : U ⊆ closure S) (k : ∀ z ∈ U, ContinuousAt g z)
    (r : ∀ z ∈ S, g z ≠ 0) :
    (∀ z ∈ U, 0 ≤ g z) ∨ (∀ z ∈ U, g z ≤ 0) := by
  have hk : ContinuousOn g S := fun z hz => (k z (s hz)).continuousWithinAt
  by_cases h : ∀ z ∈ S, 0 ≤ g z
  · left
    intro z hz
    have u : g '' S ⊆ Ici 0 := by rintro _ ⟨y,j,rfl⟩;exact h y j
    exact closure_minimal u isClosed_Ici (mem_closure_image (k z hz) (b hz))
  right
  push Not at h
  obtain ⟨a,ha,ia⟩ := h
  have u : g '' S ⊆ Iic 0 := by
    rintro _ ⟨y,j,rfl⟩
    change g y ≤ 0
    by_contra w
    obtain ⟨t,ht,e⟩ := c.intermediate_value ha j hk
      (show (0:ℝ) ∈ Icc (g a) (g y) from ⟨ia.le,le_of_not_ge w⟩)
    exact r t ht e
  exact fun z hz => closure_minimal u isClosed_Iic (mem_closure_image (k z hz) (b hz))

theorem on_analytic (a : IsComplexManifold R) [ConnectedSpace R.space]
    (h : SmoothHypersurface a.chart.atlas P) (u : P.Nonempty)
    (f : AnalyticSubset R B) (s : P ⊆ B) : B = univ := by
  by_contra d
  obtain ⟨x,hx⟩ := u
  let c := a.chart.atlas.chart x
  have m : x ∈ c.e.source := a.chart.atlas.mem x
  have t : c.e x ∈ hypersurface c.e P :=
    ⟨c.e.map_source m,show c.e.symm (c.e x) ∈ P by rwa [c.e.left_inv m]⟩
  obtain ⟨ρ,r⟩ := h c (a.chart.atlas.admits_chart x) _ t
  let g := ρ ∘ c.e
  have hh : ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ (g y = 0 → y ∈ B) := by
    have hc : ∀ᶠ z in 𝓝 (c.e x), ContDiffAt ℝ ∞ ρ z := r.regularity
    filter_upwards [c.e.open_source.eventually_mem m,
      (c.e.continuousAt m).eventually hc,(c.e.continuousAt m).eventually r.zeroSet]
      with y hy k e
    refine ⟨k.continuousAt.comp (c.e.continuousAt hy),fun j => s ?_⟩
    have l : c.e.symm (c.e y) ∈ P := ((e.mpr j).2)
    rwa [c.e.left_inv hy] at l
  have hr : x ∈ regularSet R := by rw [manifold_regular a]; trivial
  have hi : x ∉ interior B := by rw [(manifold_complement a f d).1]; simp
  obtain ⟨U,o,w,i,j,b⟩ := avoiding (example_2_31_i a) hr f hi hh
  have v : ∀ᶠ z in 𝓝 (c.e x), c.e.symm z ∈ U ∧ c.e (c.e.symm z) = z :=
    ((c.e.tendsto_symm m).eventually (o.eventually_mem w)).and
      (c.e.eventually_right_inverse (c.e.map_source m))
  apply r.regular
  rcases sign_on_dense (g:=g) j.isPreconnected inter_subset_right b (fun _ l => (i l).1)
      (fun _ l z => l.1.2 ((i l.2).2 z)) with l|l
  · have e : IsLocalMin ρ (c.e x) := by
      filter_upwards [v] with z hz
      simpa only [g,Function.comp_apply,hz.2,r.zero] using l _ hz.1
    exact e.fderiv_eq_zero
  · have e : IsLocalMax ρ (c.e x) := by
      filter_upwards [v] with z hz
      simpa only [g,Function.comp_apply,hz.2,r.zero] using l _ hz.1
    exact e.fderiv_eq_zero

end ANNS.ChapterIII.ComplexGeometry.LeviLeaf
