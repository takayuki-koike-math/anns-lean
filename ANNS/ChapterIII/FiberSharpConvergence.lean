module

public import ANNS.ChapterIII.FiberSharpNonexact

/-! # ANNS III.2.207–208. Compact-open convergence of the coboundaries after taking coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

variable {Y : Type} [TopologicalSpace Y] {base : Y → X} {fiber : Y → ℂ} {K : Set Y}

theorem max_radius (r : Radial A) (h : IsCompact K) (c : ContinuousOn fiber K)
    (p : ∀ y ∈ K, fiber y ∈ A) :
    ∃ R, Radius A R ∧ ∀ y ∈ K, ‖fiber y‖ ≤ R := by
  by_cases e : K.Nonempty
  · obtain ⟨x,hx,t⟩ := h.exists_isMaxOn e c.norm
    obtain ⟨R,hR,k⟩ := (Overlap.Inside.full r).2.2 _ (p x hx)
    rw [one_mul] at k
    exact ⟨R,hR,fun _ hy => (t hy).trans k.le⟩
  exact ⟨_,r.base,fun y hy => (e ⟨y,hy⟩).elim⟩

theorem Admissible.uniform (h : Admissible A t) (r : Radial A) (a : Edges U Torus)
    (k : IsCompact K) (c : ContinuousOn fiber K)
    (p : ∀ y ∈ K, base y ∈ U i ⊓ U j) (l : ∀ y ∈ K, fiber y ∈ A) :
    TendstoUniformlyOn (fun N y => truncation a t (Finset.range N) i j (base y) (fiber y))
      (fun y => series a t i j (base y) (fiber y)) atTop K := by
  obtain ⟨R,hR,q⟩ := max_radius r k c l
  exact tendstoUniformlyOn_tsum_nat (f := fun m y => edgeTerm a t i j m (base y) (fiber y))
    (h R hR) fun m y hy => term_bound a t m (p y hy).1 (p y hy).2 (q y hy)

theorem Admissible.compact_open (h : Admissible A t) (r : Radial A) (a : Edges U Torus)
    (c : Continuous fiber) (p : ∀ y, base y ∈ U i ⊓ U j) (l : ∀ y, fiber y ∈ A)
    {s : ℕ → C(Y, ℂ)} {v : C(Y, ℂ)}
    (hs : ∀ N y, s N y = truncation a t (Finset.range N) i j (base y) (fiber y))
    (hv : ∀ y, v y = series a t i j (base y) (fiber y)) :
    Tendsto s atTop (𝓝 v) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K k
  exact ((h.uniform r a k c.continuousOn (fun y _ => p y) (fun y _ => l y)).congr
    (Eventually.of_forall fun N y _ => (hs N y).symm)).congr_right fun y _ => (hv y).symm

end ANNS.ChapterIII.FiberExpansion.Sharp
