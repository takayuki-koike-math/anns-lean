module

public import Oka.SteinFactorSpace

/-! A surjective proper map preserves second countability. Finite unions from a countable basis cover compact fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


theorem proper_countable [SecondCountableTopology X] {j : X → Y} (h : IsProperMap j)
    (hj : Function.Surjective j) : SecondCountableTopology Y := by
  have b := isBasis_countableBasis X
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let U (s : Finset (countableBasis X)) : Set X := ⋃ w ∈ s, w.val
  let V (s : Finset (countableBasis X)) : Set Y := (j '' (U s)ᶜ)ᶜ
  refine IsTopologicalBasis.secondCountableTopology ?_ (Set.countable_range V)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨s,rfl⟩
    exact (h.isClosedMap _ (isOpen_biUnion fun w _ => b.isOpen w.property).isClosed_compl).isOpen_compl
  intro y W hy hW
  let B := {w : countableBasis X // w.val ⊆ j ⁻¹' W}
  have hp := (isProperMap_iff_isClosedMap_and_compact_fibers.mp h).2.2 y
  obtain ⟨S,hS⟩ := hp.elim_finite_subcover (fun w : B => w.val.val)
    (fun w => b.isOpen w.val.property) (by
      intro x hx
      have hw : x ∈ j ⁻¹' W := show j x ∈ W by rw [show j x = y from hx]; exact hy
      obtain ⟨u,hu,i,k⟩ := b.exists_subset_of_mem_open hw (hW.preimage h.continuous)
      exact mem_iUnion.mpr ⟨⟨⟨u,hu⟩,k⟩,i⟩)
  let s := S.image Subtype.val
  refine ⟨V s,mem_range_self _,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨w,hw,hxw⟩ := mem_iUnion₂.mp (hS (show x ∈ j ⁻¹' {y} from he))
    exact hx (mem_iUnion₂.mpr ⟨w.val,Finset.mem_image_of_mem _ hw,hxw⟩)
  · intro z hz
    obtain ⟨x,rfl⟩ := hj z
    have e : x ∈ U s := Classical.byContradiction fun he => hz ⟨x,he,rfl⟩
    obtain ⟨w,hw,hxw⟩ := mem_iUnion₂.mp e
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact v.property hxw
end Oka.Grauert.SteinFactor
