module

public import ANNSUedaBridge.RotationSemipositive
public import ANNS.ChapterIII.CartanLocalBoundary

/-! # ANNS V.3.6. Local pseudoconvexity in holomorphic coordinates. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)


/-- A chart about the specified point in which the germ of U is the germ
of a pseudoconvex domain. Cartan.domain_iff_local (III §2.10) permits the
holomorphic convexity test on a smaller coordinate patch. -/
def At (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (U : Set X) (x : X) : Prop :=
  ∃ (n : ℕ) (e : OpenPartialHomeomorph X (H n)) (V : Opens (H n)),
    x ∈ e.source ∧ ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,H n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ,E) ∞ e.symm e.target ∧
      DomainConvex V ∧ ∀ᶠ y in 𝓝 x, y ∈ U ↔ e y ∈ V

def Local (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (U : Set X) : Prop := IsOpen U ∧ ∀ x ∈ frontier U, At E U x

def Basis (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (Z : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → Z ⊆ U → ∃ V : Set X, Local E V ∧ Z ⊆ V ∧ V ⊆ U

theorem norm_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℂ → F} (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ g y)
    (hp : ∀ᶠ y in 𝓝 z, y ≠ z → ‖g y‖ < r) : ‖g z‖ < r := by
  by_contra! ht
  have hm : IsLocalMax (norm ∘ g) z := by
    filter_upwards [hp] with y hy
    by_cases he : y = z
    · rw [he]
    exact (hy he).le.trans ht
  have he := Complex.norm_eventually_eq_of_isLocalMax hg hm
  obtain ⟨y,⟨hy,h⟩,hn⟩ :=
    (((hp.and he).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and self_mem_nhdsWithin).exists
  exact (hy hn).not_ge (ht.trans h.ge)

end
end ANNS.ChapterV.Pseudoconvexity
