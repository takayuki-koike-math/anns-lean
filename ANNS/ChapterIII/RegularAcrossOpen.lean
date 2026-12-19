module

public import ANNS.ChapterIII.CycleSource

/-! # ANNS III.2.96. The base of a local morphism is holomorphic in the ambient chart -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Atlas

theorem local_regular (h : Modeled R) (k : Modeled T)
    (f : R.restrict U ⟶ T) {g : R.space → T.space}
    (e : ∀ z : U,g z.val = f.val.base z) (hx : x ∈ U) (hg : ContinuousAt g x) :
    h.atlas.RegularAt k.atlas g x := by
  let a := h.patches x
  let d := k.patches (g x)
  refine ⟨hg,?_⟩
  apply (analyticAt_pi_iff (f := fun j w ↦ d.toChart.e (g (a.toChart.e.symm w)) j)).mpr
  intro j
  have ht := represents_pull (d.coordinate j) f
  let V := (Opens.map f.val.base).obj (imageOpen d.i ⊤)
  have he : (fun z : (R.restrict U).space ↦ d.toChart.e (f.val.base z) j) =
      (fun t ↦ d.toChart.e (g t) j) ∘ (inclusion R U).val.base :=
    funext fun z ↦ congrArg (fun t ↦ d.toChart.e t j) (e z).symm
  have hu : Represents (X := R) (imageOpen (inclusion R U) V)
      (fun z ↦ d.toChart.e (g z) j) := by
    apply represents_image (inclusion R U)
    rw [← he]
    exact ht
  apply a.test hu _ a.center_mem
  refine ⟨⟨x,hx⟩,?_,rfl⟩
  change f.val.base ⟨x,hx⟩ ∈ imageOpen d.i ⊤
  rw [← e ⟨x,hx⟩]
  exact d.all d.center_mem

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
