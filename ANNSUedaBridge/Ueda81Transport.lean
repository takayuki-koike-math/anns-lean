module

public import ANNSUedaBridge.Ueda81Change

/-! # ANNS IV.8.1. The change of lifts transports the fixed-frame cocycle. -/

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

namespace SameJet

variable [T2Space X] (e : A.SameJet B ι (n+1)) (h : interior C = ∅)
    (ho : A.Order (n+1))

theorem coefficients (i j : K) (x : X) (hx : x ∈ B.domain i ∩ B.domain j) :
    (A.ueda h).coefficient (ι i) (ι j) x ⟨e.sub i hx.1,e.sub j hx.2⟩ *
        (e.units h).entry j x hx.2 =
      (B.ueda h).coefficient i j x hx * (e.units h).entry i x hx.1 := by
  let a := (A.ueda h).coefficient (ι i) (ι j) x ⟨e.sub i hx.1,e.sub j hx.2⟩
  let b := (B.ueda h).coefficient i j x hx
  apply cancel_germ h B.toCover i x hx.1
  change a * _ * germ B.toCover i x hx.1 = b * _ * germ B.toCover i x hx.1
  calc
    _ = b * (a * (scalar x (A.transition (ι i) (ι j) x) *
        germ A.toCover (ι j) x (e.sub j hx.2))) := by
      rw [B.comparison_relation h i j x hx,e.transition i j x hx,e.factor h j x hx.2]
      dsimp [b]
      ring
    _ = _ := by
      dsimp [a]
      rw [← A.comparison_relation h (ι i) (ι j) x ⟨e.sub i hx.1,e.sub j hx.2⟩,
        e.factor h i x hx.1,mul_assoc]

/-- On this refinement the frames of A form one presentation of the
prescribed section whose discrepancy can be read directly in B. -/
def presentation (e : A.SameJet B ι (n+1)) (h : interior C = ∅)
    (ho : A.Order (n+1)) : Line.Presentation (orderFrame h ho) K :=
  (e.units h).present (fun i x hx => e.reduction h i x hx)

theorem ratio_eq (i j : K) (p : C) (hi : p.val ∈ B.domain i) (hj : p.val ∈ B.domain j) :
    ((e.presentation h ho).lift i).ratio ((e.presentation h ho).lift j) p hi hj =
      Ideal.Quotient.mk _ ((B.ueda h).coefficient i j p.val ⟨hi,hj⟩) := by
  let L := e.presentation h ho
  have hu := (L.lift i).frame.isUnit.map
    (evaluation C (n+1) (L.domain i) ⟨p,hi⟩)
  apply hu.mul_left_inj.mp
  refine ((L.lift i).ratio_at (L.lift j) p hi hj).trans ?_
  change Ideal.Quotient.mk (ideal C p.val ^ (n+1+1))
       ((A.ueda h).coefficient (ι i) (ι j) p.val ⟨e.sub i hi,e.sub j hj⟩) *
       Ideal.Quotient.mk _ ((e.units h).entry j p.val hj) =
       Ideal.Quotient.mk _ ((B.ueda h).coefficient i j p.val ⟨hi,hj⟩) *
       Ideal.Quotient.mk _ ((e.units h).entry i p.val hi)
  rw [← map_mul,← map_mul,e.coefficients h i j p.val ⟨hi,hj⟩]

end SameJet

end System

end
end ANNS.ChapterIV.SmoothCurve
