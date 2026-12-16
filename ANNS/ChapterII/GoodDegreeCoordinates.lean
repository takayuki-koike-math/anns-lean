module

public import ANNS.ChapterII.GoodDegreeLifting

/-! # ANNS II.3.81. Flat transition functions and coordinates of lifted frames -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.CousinData
open scoped Classical
open Topology Filter unitInterval

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

namespace DegreeOne

variable (a : A (GX X G) V 1)

/-- A frame on Uᵢ is represented in every chart Vᵣ. Coordinates on Vᵣ change
by adding the given Čech cocycle, with the convention of I.7.26. -/
structure Coordinates (U : ι → Opens X) where
  ψ : ∀ i : ι, κ → ↥(U i) → G
  constant : ∀ i r (x : U i), x.val ∈ V r → ∀ᶠ y in 𝓝 x, ψ i r y = ψ i r x
  change : ∀ i r s (x : U i), x.val ∈ V r → x.val ∈ V s →
    ψ i r x = entry a r s x.val + ψ i s x

theorem coordinates (h : Trivializing U) (hv : iSup V = ⊤)
    (ha : d (GX X G) V 1 a = 0) : Nonempty (Coordinates a U) := by
  let : TopologicalSpace (Multiplicative G) := ⊥
  let : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  let c : Cocycle κ X (Multiplicative G) :=
    { U := sets V
      isOpen_U i := (V i).isOpen
      cover := covers hv
      transition r s x := Multiplicative.ofAdd (entry a r s x)
      continuousOn_transition r s := continuousOn_iff_continuous_domRestrict.mpr
        ((entry_local a r s).comp Multiplicative.ofAdd).continuous
      cocycle r s t x hr hs ht := congrArg Multiplicative.ofAdd (entry_add a ha r s t x hr hs ht) }
  choose w hw using exists_section (p := c.projection (F := Multiplicative G))
    c.isCoveringMap_projection c.projection_surjective h
  let ψ (i : ι) (r : κ) (x : U i) := (c.localTrivialization r (w i x)).2
  refine ⟨fun i r x ↦ (ψ i r x).toAdd,?_,?_⟩
  · intro i r x hx
    have hs : w i x ∈ (c.localTrivialization r).source :=
      (c.localTrivialization r).mem_source.mpr
        (show c.projection (w i x) ∈ c.U r by rw [hw]; exact hx)
    have hc : ContinuousAt (ψ i r) x :=
      ((c.localTrivialization r).continuousAt hs).snd.comp (w i).continuous.continuousAt
    exact hc ((isOpen_discrete {ψ i r x}).mem_nhds rfl)
  · intro i r s x hr hs
    have e := c.coordinate_change r s (w i x)
      (show c.projection (w i x) ∈ c.U r by rw [hw]; exact hr)
      (show c.projection (w i x) ∈ c.U s by rw [hw]; exact hs)
    rw [hw] at e
    exact congrArg Multiplicative.toAdd e

end DegreeOne

end ANNS.ChapterII.OrderedCech.TopologicalComparison
