module

public import ANNS.ChapterIII.LeafReparametrize
public import ANNS.ChapterIII.LeafParameters
public import ANNS.ChapterIII.HypersurfacePull

/-! # ANNS III.2.10. Transport of the tangent image under ambient biholomorphisms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {M : Set X} {f : E → H n}
  {a b : OpenPartialHomeomorph X (H n)}

theorem HorizontalAt.change (ha : A.Admits ⟨n,a⟩) (hb : A.Admits ⟨n,b⟩)
    (hc : ContinuousAt f u) (hu : f u ∈ (b.symm.trans a).source)
    (hf : HorizontalAt (hypersurface a M) ((b.symm.trans a) ∘ f) u) :
    HorizontalAt (hypersurface b M) f u := by
  let F := b.symm.trans a
  have hd := Atlas.Pure.transition hb ha
  have h₀ : ContDiffAt ℝ ∞ f u := by
    have ht : ContDiffAt ℝ ∞ F.symm (F (f u)) :=
      (hd.backward _ (hd.map hu)).contDiffAt.restrict_scalars ℝ
    apply (ht.comp (f := F ∘ f) u hf.smooth).congr_of_eventuallyEq
    exact (hc.eventually (F.open_source.eventually_mem hu)).mono fun _ h ↦ (F.left_inv h).symm
  have h₁ : HasFDerivAt F ((fderiv ℂ F (f u)).restrictScalars ℝ) (f u) :=
    (hd.forward _ hu).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have he (v : E) : fderiv ℝ (F ∘ f) u v = fderiv ℂ F (f u) (fderiv ℝ f u v) :=
    DFunLike.congr_fun (h₁.comp u (h₀.differentiableAt (by simp)).hasFDerivAt).fderiv v
  refine ⟨h₀,fun x y h ↦ hf.immersion ((he x).trans ((congrArg _ h).trans (he y).symm)),?_⟩
  obtain ⟨ρ,hr,hρ⟩ := hf.tangency
  have hr' : Defines (hypersurface a M) 2 ρ (F (f u)) := hr
  have hs : ContDiffAt ℝ 2 ρ (F (f u)) := hr'.regularity.self_of_nhds
  have h' := defining_pull hr' hd hu
  have hh : ∀ᶠ y in 𝓝 (f u), y ∈ hypersurface b M ↔
      y ∈ F.source ∩ F ⁻¹' hypersurface a M := by
    filter_upwards [F.open_source.eventually_mem hu] with y hy
    have hy' : b.symm y ∈ a.source := hy.2
    change (y ∈ b.target ∧ b.symm y ∈ M) ↔
      y ∈ F.source ∧ a (b.symm y) ∈ a.target ∧ a.symm (a (b.symm y)) ∈ M
    rw [a.left_inv hy',and_iff_right (a.map_source hy'),and_iff_right hy,and_iff_right (show y ∈ b.target from hy.1)]
  refine ⟨ρ ∘ F,⟨hh.self_of_nhds.mpr h'.mem,h'.regularity,?_,h'.regular⟩,?_⟩
  · exact (hh.and h'.zeroSet).mono fun _ h ↦ h.1.trans h.2
  intro v
  refine (tangent_pull_iff (hs.differentiableAt (by simp))
    (hd.forward _ hu).differentiableAt v).trans ((hρ _).trans ?_)
  apply exists_congr
  intro w
  rw [he]
  exact (hd.differential hu).injective.eq_iff

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
