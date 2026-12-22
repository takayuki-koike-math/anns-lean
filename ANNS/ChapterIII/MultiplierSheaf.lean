module

public import ANNS.ChapterIII.MultiplierSections
public import ANNS.ChapterIII.CompareIdeals

/-! # ANNS III.2.133. The holomorphic ideal subsheaf and its exact membership test at a stalk -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

open Atlas
variable {A : Atlas X}

def ideal (A : Atlas X) (hφ : Admissible μ φ) : DefiningIdeal A.object where
  sub := {
    obj D := sections A hφ D.unop
    map := by
      intro V W j s hs x hx
      exact (hs x (j.unop.le hx)).congr (extend_res (A := A) j.unop s hx).symm
    isSheaf := by
      intro D s hs x hx
      obtain ⟨W,i,h,hw⟩ := hs x hx
      exact (h x hw).congr (extend_res (A := A) i s hw) }

theorem on_open (hφ : Admissible μ φ) (s : A.Ring U) :
    s ∈ (ideal A hφ).onOpen U ↔ ∀ y ∈ U, Near μ φ (Atlas.extend s) y := Iff.rfl

theorem at_germ (hφ : Admissible μ φ) (s : A.Ring U) (hx : x ∈ U) :
    A.object.space.presheaf.germ U x hx s ∈ (ideal A hφ).atPoint x ↔
      Near μ φ (Atlas.extend s) x := by
  rw [DefiningIdeal.germ_mem_iff]
  constructor
  · rintro ⟨V,i,hv,h⟩
    exact (h x hv).congr (extend_res i s hv)
  · intro h
    obtain ⟨T,ht,ho,hy⟩ := mem_nhds_iff.mp (h.eventually.and (U.isOpen.mem_nhds hx))
    let V : Opens X := ⟨T,ho⟩
    let i : V ⟶ U := homOfLE (show V ≤ U from fun _ hz ↦ (ht hz).2)
    refine ⟨V,i,hy,?_⟩
    intro y hv
    exact (ht hv).1.congr (extend_res i s hv).symm

theorem at_function (hφ : Admissible μ φ) (hf : ∀ y ∈ U, A.Good f y) (hx : x ∈ U) :
    A.object.space.presheaf.germ U x hx (A.ofGood U f hf) ∈ (ideal A hφ).atPoint x ↔
      Near μ φ f x := by
  rw [at_germ]
  have he : Atlas.extend (A.ofGood U f hf) =ᶠ[𝓝 x] f := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact extend_at _ hy
  exact ⟨fun h ↦ h.congr he,fun h ↦ h.congr he.symm⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
