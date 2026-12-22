module

public import ANNS.ChapterIII.FiberOverlapSynthesis
public import ANNS.ChapterIII.FiberNormalFrames

/-! # ANNS III.2.206. Refining product neighborhoods and changing a local unitary coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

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

namespace Overlap

theorem eventual_transition (a : Edges U Torus) {i j : I} (hi : x ∈ U i) (hj : x ∈ U j) :
    ∀ᶠ y in 𝓝 x, transition a i j y = transition a i j x := by
  let W := U i ⊓ U j
  let z : W := ⟨x,hi,hj⟩
  have h : IsLocallyConstant (fun y : W => transition a i j y.val) :=
    (Transition.value_local a i j).comp UedaEstimate.point
  have k : ∀ᶠ y : W in 𝓝 z, transition a i j y.val = transition a i j x :=
    h.eventually_eq z
  change ∀ᶠ y in 𝓝 (z.val), transition a i j y = transition a i j x
  rw [← W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z]
  exact k

end Overlap

theorem ProductHol.continuous (h : ProductHol B W A F) :
    ContinuousOn (uncurry F) ((W : Set X) ×ˢ (A : Set ℂ)) := by
  rintro ⟨y,z⟩ ⟨hy,hz⟩
  let a := (B.chart y).e
  have m : y ∈ a.source := B.mem y
  have k := h y (a y,z) ⟨window_mem B hy,hz⟩
  have t : ContinuousAt (fun v : X × ℂ => (a v.1,v.2)) (y,z) :=
    ((a.continuousAt m).comp continuousAt_fst).prodMk continuousAt_snd
  apply ContinuousAt.continuousWithinAt
  apply (k.continuousAt.comp (f := fun v : X × ℂ => (a v.1,v.2)) t).congr
  filter_upwards [continuousAt_fst.eventually (a.eventually_left_inverse m)] with v hv
  exact congrArg (fun s => F s v.2) hv

theorem ProductHol.sub (h : ProductHol B W A F) (k : ProductHol B W A G) :
    ProductHol B W A (fun x z => F x z - G x z) :=
  fun y v hv => (h y v hv).sub (k y v hv)

theorem ProductHol.add (h : ProductHol B W A F) (k : ProductHol B W A G) :
    ProductHol B W A (fun x z => F x z + G x z) :=
  fun y v hv => (h y v hv).add (k y v hv)

theorem ProductHol.of_local
    (k : ∀ x ∈ W, ∃ V : Opens X, x ∈ V ∧ ∃ G : X → ℂ → ℂ, ProductHol B V A G ∧
      ∀ y ∈ V, ∀ z ∈ A, F y z = G y z) : ProductHol B W A F := by
  intro y v hv
  obtain ⟨V,hV,G,hG,e⟩ := k _ hv.1.2
  have hx : v ∈ window B V y ×ˢ (A : Set ℂ) := ⟨⟨hv.1.1,hV⟩,hv.2⟩
  apply (hG y v hx).congr
  filter_upwards [((window_open B V y).prod A.isOpen).eventually_mem hx] with w hw
  exact (e _ hw.1.2 _ hw.2).symm

theorem ProductHol.transition_rotate (h : ProductHol B W A F) (r : Radial A)
    (a : Edges U Torus) {i j : I} (hi : W ≤ U i) (hj : W ≤ U j) :
    ProductHol B W A (fun y w => F y ((UedaEstimate.Cech.transition a i j y)⁻¹ * w)) := by
  apply ProductHol.of_local
  intro y hy
  obtain ⟨V,d,o,k⟩ := mem_nhds_iff.mp
    ((W.isOpen.eventually_mem hy).and (Overlap.eventual_transition a (hi hy) (hj hy)))
  refine ⟨⟨V,o⟩,k,_,(h.rotate r (Overlap.inverse_norm a i j y)).mono
    (fun _ hx => (d hx).1) le_rfl,?_⟩
  intro x hx z _
  rw [(d hx).2]

end ANNS.ChapterIII.FiberExpansion
