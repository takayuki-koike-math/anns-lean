module

public import ANNS.ChapterIII.PerezExteriorOnto

/-! # ANNS III.3.23(i). Locally uniform convergence of inverses at finite points

The inverse values outside the actual domains of the partial homeomorphisms
are immaterial. Around each limit point in the filled exterior, the domains
eventually contain a fixed open disk.
-/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

theorem exterior_inverse_locally_uniform
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {f : ℂ → ℂ}
    {K : ℕ → NonemptyCompacts ℂ} {V : Set ℂ}
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hf : AnalyticOnNhd ℂ f {x : ℂ | 1 < ‖x‖})
    (hi : InjOn f {x : ℂ | 1 < ‖x‖})
    (ht : TendstoLocallyUniformlyOn (fun i x => h i x) f atTop {x : ℂ | 1 < ‖x‖})
    (ho : f '' {x : ℂ | 1 < ‖x‖} = V) :
    (∀ x ∈ V, ∃ r > 0, ∀ᶠ i in atTop, ball x r ⊆ (h i).target) ∧
    ∃ g : ℂ → ℂ, MapsTo g V {x : ℂ | 1 < ‖x‖} ∧ RightInvOn g f V ∧
      LeftInvOn g f {x : ℂ | 1 < ‖x‖} ∧
      TendstoLocallyUniformlyOn (fun i y => (h i).symm y) g atTop V := by
  let D := {x : ℂ | 1 < ‖x‖}
  have ex : ∀ y ∈ V, ∃ z ∈ D, f z = y := by
    intro y hy
    exact (show y ∈ f '' D by rw [show f '' D = V from ho]; exact hy)
  let g : ℂ → ℂ := fun y => if hy : y ∈ V then (ex y hy).choose else 0
  have hg (y : ℂ) (hy : y ∈ V) : g y ∈ D ∧ f (g y) = y := by
    simpa only [g,dite_eq_left hy] using (ex y hy).choose_spec
  refine ⟨?_,g,fun y hy => (hg y hy).1,fun y hy => (hg y hy).2,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := ex x hx
    obtain ⟨r,hr,he⟩ := exterior_local_coverage univ_mem hz hh hf hi ht
    refine ⟨r,hr,?_⟩
    filter_upwards [he] with i hcov
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hcov hy
    exact (h i).map_source hu.1
  · intro z hz
    have hV : f z ∈ V := ho ▸ mem_image_of_mem _ hz
    exact hi (hg _ hV).1 hz (hg _ hV).2
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨z,hz,rfl⟩ := ex x hx
  obtain ⟨r,hr,he⟩ := exterior_local_coverage
    (ball_mem_nhds z (by positivity : 0 < ε / 3)) hz hh hf hi ht
  have bound : ∀ᶠ i in atTop, ∀ y ∈ ball (f z) r, dist ((h i).symm y) z < ε / 3 := by
    filter_upwards [he] with i hcov
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hcov hy
    rw [(h i).left_inv hu.1]
    exact mem_ball.mp hu.2
  refine ⟨ball (f z) r ∩ V, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [bound] with i hb
  intro y hy
  have ht' : Tendsto (fun i => (h i).symm y) atTop (𝓝 (g y)) := by
    have heq : Tendsto (fun _ : ℕ => y) atTop (𝓝 (f (g y))) := by
      rw [(hg y hy.2).2]
      exact tendsto_const_nhds
    exact exterior_inverse_convergence heq (hg y hy.2).1 hh hf hi ht
  have hlim : dist (g y) z ≤ ε / 3 :=
    le_of_tendsto (ht'.dist tendsto_const_nhds) (bound.mono (fun _ h' => (h' y hy.1).le))
  apply lt_of_le_of_lt (dist_triangle _ z _)
  rw [dist_comm z]
  linarith [hb y hy.1]

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
