module

public import ANNS.ChapterIII.BumpControl

/-! # ANNS III.2.158. Every intermediate boundary is smooth and strongly pseudoconvex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}
variable {a : Coordinate A} {s : Site A} {K : Set X}

theorem Regular.not_min (r : Regular A v p) : ¬ IsLocalMin v p := by
  obtain ⟨a,m,g⟩ := r
  intro h
  have b : IsLocalMin v (a.e.symm (a.e p)) := by rwa [a.e.left_inv m]
  exact g (b.comp_continuous (a.e.continuousAt_symm (a.e.map_source m))).fderiv_eq_zero

theorem frontier_zero (d : ContinuousAt v p) (e : ∀ᶠ y in 𝓝 p, y ∈ U ↔ v y < 0)
    (x : p ∈ frontier (U : Set X)) : v p = 0 := by
  have g : p ∉ U := by
    intro i
    apply x.2
    rwa [U.isOpen.interior_eq]
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt (mt e.self_of_nhds.mpr g))
  intro h
  obtain ⟨y,hy,ey,vy⟩ := ((mem_closure_iff_frequently.mp x.1).and_eventually
    (e.and (d.eventually (lt_mem_nhds h)))).exists
  exact (ey.mp hy).not_ge vy.le

theorem frontier_regular (r : Regular A v p) (m : v p = 0)
    (e : ∀ᶠ y in 𝓝 p, y ∈ U ↔ v y < 0) : p ∈ frontier (U : Set X) := by
  refine ⟨?_,fun h => (e.self_of_nhds.mp (interior_subset h)).ne m⟩
  by_contra h
  apply r.not_min
  filter_upwards [e,isClosed_closure.isOpen_compl.mem_nhds h] with y hy b
  show v p ≤ v y
  rw [m]
  exact le_of_not_gt (fun k => b (subset_closure (hy.mpr k)))

theorem StrictDefiner.strong (b : StrictDefiner A v U) : StrongBoundary A U := by
  intro x hx
  obtain ⟨a,m,g⟩ := b.regular x hx
  obtain ⟨_,l,e⟩ := b.defines x hx
  obtain ⟨d,s⟩ := a.strict_coord m l
  refine ⟨a,v ∘ a.e.symm,⟨m,⟨?_,?_,?_,g⟩,?_⟩,fun _ _ h => (Chain.strict_at d).mp s _ h⟩
  · change a.e.symm (a.e x) ∈ frontier (U : Set X)
    rwa [a.e.left_inv m]
  · filter_upwards [a.e.open_target.mem_nhds (a.e.map_source m)] with y hy
    exact b.smooth a _ hy
  · filter_upwards [(a.e.tendsto_symm m).eventually e.eventually_nhds,
      (a.e.tendsto_symm m).eventually (b.smooth.regular_open.eventually_mem (b.regular _ hx))]
      with z hz rz
    exact ⟨fun hy => (b.defines _ hy).1,fun hy => frontier_regular rz hy hz⟩
  filter_upwards [e,a.e.eventually_left_inverse m] with y hy h
  simpa only [Function.comp_apply,h] using hy

theorem Valid.difference (h : Valid P v V) (j : ι) {t : ℝ}
    (g : (P j).Good (lower (P j) t v)) :
    ((P j).enlarge V g : Set X) ⊆ (V : Set X) ∪ tsupport (P j).bump := by
  intro x hx
  rcases Site.mem_enlarge.mp hx with i|⟨m,u⟩
  · exact Or.inl i
  by_cases z : (P j).bump x = 0
  · exact Or.inl ((h.desc _ x m).mpr (by simpa [lower,z] using u))
  exact Or.inr (subset_tsupport _ z)

theorem ChainOf.frontier_inside [T2Space X] (h : ChainOf P D₀ U v V)
    (l : ∀ x ∈ frontier (U : Set X), ∃ i, x ∈ (P i).dom) :
    ∀ x ∈ frontier (V : Set X), ∃ i, x ∈ (P i).dom := by
  induction h with
  | start => exact l
  | @step u Q b j t ht g e ih =>
    intro x hx
    have m := closure_mono (b.valid.difference j (g j)) hx.1
    rw [closure_union,(isClosed_tsupport _).closure_eq] at m
    rcases m with y|y
    · exact ih x ⟨y,fun z => hx.2 (interior_mono
        (show (Q : Set X) ⊆ (P j).enlarge Q (g j) from fun _ r => Or.inl r) z)⟩
    exact ⟨j,(P j).b.support y⟩

theorem ChainOf.strict_definer [T2Space X] (h : ChainOf P (StrictControl P) U v V)
    (l : ∀ x ∈ frontier (U : Set X), ∃ i, x ∈ (P i).dom) : StrictDefiner A v V := by
  have g := h.extra.1
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨i,m⟩ := h.frontier_inside l x hx
    exact h.extra.2 i x ((P i).b.subset m)
  intro x hx
  obtain ⟨i,m⟩ := h.frontier_inside l x hx
  have u : ∀ᶠ y in 𝓝 x, y ∈ V ↔ v y < 0 :=
    ((P i).dom.isOpen.eventually_mem m).mono (h.valid.desc i)
  exact ⟨frontier_zero (g.cont (a := (P i).b.a) m.1) u hx,
    (P i).strict (h.valid.good i) g m,u⟩

end ANNS.ChapterIII.Bumping.Support
