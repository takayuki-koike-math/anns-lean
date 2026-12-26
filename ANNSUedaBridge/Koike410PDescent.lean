module

public import ANNSUedaBridge.Koike410PFlatFrame

/-! # ANNS V.4.10. Gluing affine sections from compatible coefficients on a refinement -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

namespace Ruled

/-- Local coefficients expressed using arbitrary members of the original cover.
The index map need not be injective or surjective. -/
theorem glue_section {K : Type} {σ : K → J} {U : K → Set X} {r : K → X → ℂ}
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (hs : ∀ i, U i ⊆ D.U (σ i)) (hr : ∀ i x, x ∈ U i → A.Good (r i) x)
    (he : ∀ i j x, x ∈ U i → x ∈ U j →
      r i x = slope D (σ i) (σ j) x * r j x + D.a (σ i) (σ j) x) :
    D.HasSection := by
  choose k hk using cover
  let s (x : X) := D.put (σ (k x)) (x,r (k x) x)
  have p : RightInverse s D.π := fun x => D.proj _ _ _ (hs (k x) (hk x))
  refine ⟨s,?_,p⟩
  intro x
  let i := k x
  have h := hk x
  let g (u : X) := (u,r i u)
  have f : A.RegularAt (A.prod line) g x :=
    (A.identity x).pair (line_iff.mpr (hr i x h))
  apply ((D.inv (σ i) x (r i x) (hs i h)).comp (F := g) f).congr
  filter_upwards [(ho i).mem_nhds h] with u hu
  have w : D.π (s u) ∈ D.U (σ i) := by rw [p u];exact hs i hu
  have a := D.recover (σ i) (s u) w
  rw [D.change _ (σ (k u)) _ w (by rw [p u];exact hs (k u) (hk u)),p u] at a
  have b : D.w (σ (k u)) (s u) = r (k u) u := D.coord _ _ _ (hs (k u) (hk u))
  rw [b] at a
  change D.put (σ i) (u,r i u) = _
  rw [he i (k u) u hu (hk u)]
  exact a

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
