module

public import ANNS.ChapterIII.BoundaryHullCore

/-! # ANNS §2.10. Continuity principle for holomorphic discs with a compact boundary trace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}

/-- An analytic disc lies above the holomorphic hull of its boundary
    in the sense that the centre belongs to that hull. -/
theorem centre_in_hull (a : AnalyticOnNhd ℂ F (closedBall z r))
    (i : MapsTo F (closedBall z r) Ω) (t : 0 < r)
    {K : Set (H n)} (j : MapsTo F (sphere z r) K) :
    (⟨F z,i (mem_closedBall_self t.le)⟩ : Ω) ∈
      Radial.hull ((Subtype.val : Ω → H n) ⁻¹' K) := by
  intro s b hb
  let f := Oka.AnalyticSheaf.functionOfSection Ω ⊤ (E := H n) s
  have k : AnalyticOnNhd ℂ f Ω := by
    simpa only [Oka.AnalyticSheaf.ambientOpen_top] using
      Oka.AnalyticSheaf.functionOfSection_analytic Ω ⊤ s
  have d (x : Ω) : f x.val = (Oka.Stein.manifold (H n) Ω).val s x :=
    Oka.AnalyticSheaf.functionOfSection_value Ω ⊤ s ⟨x,trivial⟩
  have p : AnalyticOnNhd ℂ (f ∘ F) (closedBall z r) :=
    fun y hy => (k _ (i hy)).comp (a y hy)
  have bnd : ∀ y ∈ frontier (ball z r), ‖(f ∘ F) y‖ ≤ b := by
    intro y hy
    have v := frontier_ball_subset_sphere hy
    let x : Ω := ⟨F y,i (sphere_subset_closedBall v)⟩
    exact (congrArg norm (d x)).le.trans (hb x (j v))
  have l := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (p.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl bnd
    (subset_closure (mem_ball_self t))
  exact (congrArg norm (d ⟨F z,i (mem_closedBall_self t.le)⟩)).symm.le.trans l

/-- Only convergence at the centre is needed. The closed discs need
    not have a common parametrization at the limit. -/
theorem continuity_principle (h : DomainConvex Ω)
    {ι : Type} {l : Filter ι} [NeBot l] {G : ι → ℂ → H n} (t : 0 < r)
    {K : Set (H n)} (c : IsCompact K) (j : K ⊆ Ω)
    (e : ∀ᶠ s in l, AnalyticOnNhd ℂ (G s) (closedBall z r) ∧
      MapsTo (G s) (closedBall z r) Ω ∧ MapsTo (G s) (sphere z r) K)
    (d : Tendsto (fun s => G s z) l (𝓝 p)) : p ∈ Ω := by
  have k := Bumping.Runge.compact_preimage c j
  have b : IsCompact (Radial.carrier (Radial.hull ((Subtype.val : Ω → H n) ⁻¹' K))) :=
    (h _ k).image continuous_subtypeVal
  have a := b.isClosed.mem_of_tendsto d (by
    filter_upwards [e] with s hs
    exact ⟨_,centre_in_hull hs.1 hs.2.1 t hs.2.2,rfl⟩)
  obtain ⟨x,_,rfl⟩ := a
  exact x.property

end ANNS.ChapterIII.Cartan.Boundary
