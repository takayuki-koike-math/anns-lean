module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Tactic

/-! # The vector-valued approximation step of ANNS I.8.12

mathlib supplies the smooth approximation with pointwise precision. Subtracting a
smooth extension and preserving the zero set gives relative approximation, without
assuming that the original function is smooth on a whole neighborhood of the set.
The extension from a closed submanifold and the general target remain separate work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff Topology Manifold

namespace ANNS.WhitneyVectorApproximation

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]

def affineRel (f g : C(M,F)) {S : Set M} (he : EqOn g f S) :
    ContinuousMap.HomotopyRel f g S where
  toHomotopy := ContinuousMap.Homotopy.affine f g
  prop' := by
    intro t x hx
    change AffineMap.lineMap (f x) (g x) (t : ℝ)=f x
    rw [he hx]
    simp

variable [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]

/-- Smooth local extensions along a closed set glue to one global extension. -/
theorem exists_smooth_extension {f : M → F} {S : Set M} (hS : IsClosed S)
    (hloc : ∀ x ∈ S,∃ U ∈ 𝓝 x,∃ g : M → F,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g U ∧ EqOn g f (U ∩ S)) :
    ∃ g : M → F,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g ∧ EqOn g f S := by
  let t : M → Set F := fun x ↦ {z | x ∈ S → z=f x}
  have ht (x : M) : Convex ℝ (t x) := (convex_singleton (f x)).setOfPred_const_imp
  have hlocal : ∀ x : M,∃ U ∈ 𝓝 x,∃ g : M → F,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g U ∧ ∀ y ∈ U,g y ∈ t y := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨U,hU,g,hg,he⟩ := hloc x hx
      exact ⟨U,hU,g,hg,fun y hy hys ↦ he ⟨hy,hys⟩⟩
    · exact ⟨Sᶜ,hS.isOpen_compl.mem_nhds hx,fun _ ↦ 0,contMDiffOn_const,
        fun _ hy hys ↦ False.elim (hy hys)⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) ht hlocal
  exact ⟨g,g.contMDiff,fun x hx ↦ hg x hx⟩

theorem exists_relative_approximation {f g₀ : M → F} (hf : Continuous f)
    (hg₀ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g₀) {S : Set M} (he : EqOn g₀ f S)
    {ε : M → ℝ} (hε : Continuous ε) (hpos : ∀ x,0<ε x) :
    ∃ g : M → F,∃ hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g,
      (∀ x,dist (g x) (f x)<ε x) ∧ EqOn g f S ∧
      Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ S) := by
  obtain ⟨h,hclose,hsupp⟩ := (hf.sub hg₀.continuous).exists_contMDiff_approx
    𝓘(ℝ,E) (⊤ : ℕ∞) hε hpos
  let g : M → F := fun x ↦ h x+g₀ x
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g := h.contMDiff.add hg₀
  have hge : EqOn g f S := by
    intro x hx
    have hh : h x=0 := by
      by_contra hn
      have hne := hsupp hn
      apply hne
      change f x-g₀ x=0
      rw [he hx,sub_self]
    dsimp [g]
    rw [hh,zero_add,he hx]
  refine ⟨g,hg,?_,hge,⟨affineRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ hge⟩⟩
  intro x
  convert hclose x using 1
  rw [dist_eq_norm,dist_eq_norm]
  congr 1
  change h x+g₀ x-f x=h x-(f x-g₀ x)
  abel

theorem exists_approximation {f : M → F} (hf : Continuous f)
    {ε : M → ℝ} (hε : Continuous ε) (hpos : ∀ x,0<ε x) :
    ∃ g : M → F,∃ hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g,
      (∀ x,dist (g x) (f x)<ε x) ∧
      Nonempty (ContinuousMap.Homotopy ⟨f,hf⟩ ⟨g,hg.continuous⟩) := by
  obtain ⟨g,hg,hclose,_,hH⟩ := exists_relative_approximation (E := E) hf
    (g₀ := fun _ ↦ 0) contMDiff_const (S := ∅) (fun _ hx ↦ False.elim hx) hε hpos
  exact ⟨g,hg,hclose,⟨hH.some.toHomotopy⟩⟩

/-- The relative vector-target theorem with local smooth extensions on the closed set. -/
theorem exists_relative_approximation_of_local {f : M → F} (hf : Continuous f)
    {S : Set M} (hS : IsClosed S)
    (hloc : ∀ x ∈ S,∃ U ∈ 𝓝 x,∃ g : M → F,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g U ∧ EqOn g f (U ∩ S))
    {ε : M → ℝ} (hε : Continuous ε) (hpos : ∀ x,0<ε x) :
    ∃ g : M → F,∃ hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g,
      (∀ x,dist (g x) (f x)<ε x) ∧ EqOn g f S ∧
      Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ S) := by
  obtain ⟨g₀,hg₀,he⟩ := exists_smooth_extension hS hloc
  exact exists_relative_approximation hf hg₀ he hε hpos

end ANNS.WhitneyVectorApproximation
