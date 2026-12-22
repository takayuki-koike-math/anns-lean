module

public import ANNS.ChapterIII.FiberPeriodicControl

/-! # ANNS III.2.209. For finite monodromy, coefficientwise exactness suffices without shrinking. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1890000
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
variable {m : ℕ} {i : I}

variable [CompactSpace X] [ConnectedSpace X] [T2Space X]
variable (hu : iSup U = ⊤) (ha : Closed a) (hm : 0 < m)
    (e : addOrderOf (classOf hu a ha) = m) (p : FiberExpansion.Normalized a m)
include hm e p

theorem CoefficientsVanish.periodic (h : CoefficientsVanish B a A F₁)
    (hf : Pairwise B U A F₁) (r : Radial A) : Exact B a A F₁ := by
  obtain ⟨Q⟩ := shrink hu
  obtain ⟨b,v,k,z,y⟩ := Q.primitive_anchor p h hf r
  have d := Q.periodic_control hu ha hm e hf r v k y
  have t : Inside A A (Rate.alpha (fun _ => 1)) := by
    rw [constant_rate.2]
    exact Inside.full r
  exact ⟨_,((d.somePatch constant_rate.1 t v r z).global hf r k).2⟩

theorem periodic_criterion (hf : Pairwise B U A F₁) (r : Radial A) :
    Exact B a A F₁ ↔ CoefficientsVanish B a A F₁ :=
  ⟨fun h => h.vanish r,fun h => h.periodic hu ha hm e p hf r⟩

theorem periodic_difference (f : Pairwise B U A F₁) (g : Pairwise B U A F₂)
    (r : Radial A) :
    Exact B a A (fun i j x w => F₁ i j x w - F₂ i j x w) ↔
      CoefficientsVanish B a A (fun i j x w => F₁ i j x w - F₂ i j x w) :=
  periodic_criterion hu ha hm e p (fun i j => (f i j).sub (g i j)) r

end ANNS.ChapterIII.FiberExpansion.Overlap
