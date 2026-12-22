module

public import ANNS.ChapterIII.EscapingCentres

/-! # ANNS III.2.148. The local boundary pole and the explicit family of discs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}

/-- The index i permits any negative eigenvalue in the list of III.1.14. -/
theorem negative_discs (s : Side Ω ρ x) (l : IsEigenlist ρ x r)
    {i : Fin m} (k : r i < 0) :
    ∃ (a : Chart Ω ρ x r) (δ : ℝ), a.Fits i δ ∧ IsCompact (a.circles i δ) ∧
      a.circles i δ ⊆ Ω ∧
      (∀ t ∈ Ioc 0 δ, AnalyticOnNhd ℂ (a.disc i δ t) (closedBall 0 1) ∧
        MapsTo (a.disc i δ t) (closedBall 0 1) Ω ∧
        a.disc i δ t 0 ∈ Radial.carrier (Radial.hull
          ((Subtype.val : Ω → H (m+1)) ⁻¹' a.circles i δ))) ∧
      Tendsto (fun t => a.disc i δ t 0) (𝓝[>] 0) (𝓝 x) ∧
      ¬IsCompact (Radial.hull ((Subtype.val : Ω → H (m+1)) ⁻¹' a.circles i δ)) := by
  obtain ⟨a⟩ := chart_exists s l
  obtain ⟨δ,b⟩ := a.cylinder k
  exact ⟨a,δ,b,b.compact,b.contains,fun _ h => ⟨b.analytic ⟨h.1.le,h.2⟩,
    b.inside h,b.centre_in_hull h⟩,b.centres,b.noncompact s⟩

theorem negative_not_convex (s : Side Ω ρ x) (l : IsEigenlist ρ x r)
    {i : Fin m} (k : r i < 0) : ¬DomainConvex Ω := by
  obtain ⟨_,_,_,c,j,_,_,e⟩ := negative_discs s l k
  exact fun h => e (h _ (Bumping.Runge.compact_preimage c j))

end ANNS.ChapterIII.Cartan.Boundary.Supporting
