module

public import ANNS.ChapterIII.FiberConvergenceRegion

/-! # ANNS III.2.206. Solving the original overlap equations on discs and entire fibers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}

def Exact (B : Atlas X) (a : Edges U Torus) (A : Opens ℂ) (F : I → I → X → ℂ → ℂ) : Prop :=
  ∃ s : I → X → ℂ → ℂ, Solves B a A F s

theorem Exact.vanish (h : Exact B a A F₁) (r : Radial A) : CoefficientsVanish B a A F₁ :=
  h.choose_spec.vanish r

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a) (e : Class X ℝ ≃ₗ[ℝ] E) (hd : Larger e.toLinearMap d)
variable (hn : ¬ IsOfFinAddOrder (classOf hu a ha))

include hd hn

theorem converges (hf : Pairwise B U A F₁) (r : Radial A) (q : Radial D)
    (p : Inside A D (Rate.alpha (distances e.toLinearMap d (classOf hu a ha))))
    (hb : ∀ n, Hol B U (b₀ n)) (k : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n))
    (hz : 0 ∈ A → ∀ n : ℕ, b₀ (.negSucc n) = 0) :
    Sums U D b₀ (summed b₀) ∧ Solves B a D F₁ (summed b₀) := by
  obtain ⟨Q⟩ := shrink hu
  have h := Q.control hd hu ha hf r hb k
  exact (h.somePatch (distance_data (B := B) e hd hn) p hb r hz).shrink hf r q p.1 k

theorem CoefficientsVanish.solve (h : CoefficientsVanish B a A F₁)
    (hf : Pairwise B U A F₁) (r : Radial A) (q : Radial D)
    (p : Inside A D (Rate.alpha (distances e.toLinearMap d (classOf hu a ha)))) :
    Exact B a D F₁ := by
  obtain ⟨b,hb,k,hz⟩ := h.primitives hf r
  exact ⟨_,(converges hu ha e hd hn hf r q p hb k hz).2⟩

theorem primitive_iff (hf : Pairwise B U A F₁) (r : Radial A)
    (p : Inside A A (Rate.alpha (distances e.toLinearMap d (classOf hu a ha)))) :
    Exact B a A F₁ ↔ CoefficientsVanish B a A F₁ :=
  ⟨fun h => h.vanish r,fun h => h.solve hu ha e hd hn hf r r p⟩

theorem full (hf : Pairwise B U A F₁) (r : Radial A)
    (k : Rate.alpha (distances e.toLinearMap d (classOf hu a ha)) = 1) :
    Exact B a A F₁ ↔ CoefficientsVanish B a A F₁ :=
  primitive_iff hu ha e hd hn hf r (k.symm ▸ Inside.full r)

open Kazama Kazama.Suspension

theorem entire (hf : Pairwise B U ⊤ F₁)
    (k : 0 < Rate.alpha (distances e.toLinearMap d (classOf hu a ha))) :
    Exact B a ⊤ F₁ ↔ CoefficientsVanish B a ⊤ F₁ :=
  primitive_iff hu ha e hd hn hf plane (Inside.plane k)

theorem punctured_entire (hf : Pairwise B U starPlane F₁)
    (k : 0 < Rate.alpha (distances e.toLinearMap d (classOf hu a ha))) :
    Exact B a starPlane F₁ ↔ CoefficientsVanish B a starPlane F₁ :=
  primitive_iff hu ha e hd hn hf punctured (Inside.punctured k)

theorem CoefficientsVanish.disk (b : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (k : s ≤ Rate.alpha (distances e.toLinearMap d (classOf hu a ha)) * r)
    (hf : Pairwise B U (disc b r) F₁) (h : CoefficientsVanish B a (disc b r) F₁) :
    Exact B a (disc b s) F₁ :=
  h.solve hu ha e hd hn hf (Laurent.disk b hr) (Laurent.disk b hs)
    (Inside.disk b hr hs (distance_data (B := B) e hd hn).le_one k)

end ANNS.ChapterIII.FiberExpansion.Overlap
