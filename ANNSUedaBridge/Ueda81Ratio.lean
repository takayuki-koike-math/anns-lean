module

public import ANNSUedaBridge.Ueda81Specified

/-! # ANNS IV.8.1. Cancel the local Cartier generator without forgetting the prescribed jet. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

variable (h : interior C = ∅)

include h in
/-- Passing from the two defining equations to their ratio shifts the
filtration down by exactly one. This also works on disconnected overlaps. -/
theorem jet_iff_ratio {i : J} {j : K} {x : X}
    (hi : x ∈ A.domain i) (hj : x ∈ C ∩ B.domain j) (a : Stalk x)
    (eq : germ A.toCover i x hi = a * germ B.toCover j x hj.2) (n : ℕ) :
    germ B.toCover j x hj.2 - germ A.toCover i x hi ∈ ideal C x ^ (n+1+1) ↔
      Ideal.Quotient.mk (ideal C x ^ (n+1)) a = 1 := by
  rw [← map_one (Ideal.Quotient.mk (ideal C x ^ (n+1))),Ideal.Quotient.eq,
    ← mul_generator_mem_power_succ_iff _ (germ B.toCover j x hj.2)
      (B.generates j x hj) (cancel_germ h B.toCover j x hj.2) _ (n+1)]
  rw [sub_mul,one_mul,← eq]
  exact sub_mem_comm_iff

/-- Equality with the original defining system in the chosen refinement. -/
theorem adjusted_factor (A : System C J Ω) (L : Line.LiftCover A.domain C K)
    (i : K) (x : X) (hx : x ∈ L.V i) :
    germ A.toCover (L.ι i) x (L.sub i hx) =
      L.entry i x hx * germ (A.adjustedSystem L).toCover i x hx := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(L.isOpen i).mem_nhds hx] with y hy
  exact (A.adjusted_mul L i y hy).trans (mul_comm _ _)

end System

end
end ANNS.ChapterIV.SmoothCurve
