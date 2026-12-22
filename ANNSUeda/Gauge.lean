module

public import ANNSUeda.Type

/-! # ANNS IV.8.13. Ratios of defining functions with unitary first jets. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

theorem empty (h : Smooth C) [T2Space X] (hc : IsCompact C) : interior C = ∅ :=
  reduced_curve_empty_interior C (h.reduced hc.isClosed)
    (Ueda.Manuscript.surfaceCartanCore_from_anns X).cartier
    (Ueda.Manuscript.surfaceCartanCore_from_anns X).reduced

theorem cancel_germ (h : interior C = ∅) (D : Cover C J Ω)
    (i : J) (x : X) (hx : x ∈ D.domain i) :
    Injective (fun z : Stalk x => z * germ D i x hx) :=
  Main.scalarPointGerm_mul_injective_of_empty_interior C (D.domain i) h (D.isOpen i)
    (D.coord i) (D.holomorphic i)
    (fun y hy hn e => hn ((D.zero_iff i y hy).mp e)) x hx

theorem transport_first {R : Type} [CommRing R] (I : Ideal R) (u v a b s t : R)
    (hv : Ideal.span {v} = I) (hin : Injective fun z : R => z * v)
    (hs : s * v - u ∈ I ^ 2) (ht : t * (b * v) - a * u ∈ I ^ 2) :
    Ideal.Quotient.mk I (a * s) = Ideal.Quotient.mk I (t * b) := by
  apply Ideal.Quotient.eq.mpr
  apply (Main.mul_generator_mem_square_iff I v hv hin _).mp
  rw [show (a * s - t * b) * v = a * (s * v - u) - (t * (b * v) - a * u) by ring]
  exact (I ^ 2).sub_mem (Ideal.mul_mem_left _ _ hs) ht

namespace Gauge
variable (R : Main.CommonUnitRefinement A.toCover B.toCover L)

theorem comparison (h : interior C = ∅) (ha : A.Order 1) (hb : B.Order 1)
    (i j : L) (x : X) (hx : x ∈ C ∩ (R.domain i ∩ R.domain j)) :
    R.coefficient i x * A.transition (R.source i) (R.source j) x =
      B.transition (R.target i) (R.target j) x * R.coefficient j x := by
  let a := R.coefficientGerm i x hx.2.1
  let b := R.coefficientGerm j x hx.2.2
  let s := scalar x (A.transition (R.source i) (R.source j) x)
  let t := scalar x (B.transition (R.target i) (R.target j) x)
  have hi := ha (R.source i) (R.source j) x ⟨hx.1,R.in_source i hx.2.1,R.in_source j hx.2.2⟩
  have hj : t * R.targetGerm j x hx.2.2 - R.targetGerm i x hx.2.1 ∈ ideal C x ^ 2 :=
    hb (R.target i) (R.target j) x ⟨hx.1,R.in_target i hx.2.1,R.in_target j hx.2.2⟩
  rw [R.targetGerm_eq,R.targetGerm_eq] at hj
  have hm := transport_first (ideal C x) (R.sourceGerm i x hx.2.1) (R.sourceGerm j x hx.2.2)
    a b s t (R.sourceGerm_generates j x ⟨hx.1,hx.2.2⟩)
    (cancel_germ h A.toCover (R.source j) x (R.in_source j hx.2.2)) hi hj
  have he := congrArg (Conormal.pointValue (E := ℂ × ℂ) C ⟨x,hx.1⟩) hm
  change holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (mem_singleton x) (a*s) =
    holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (mem_singleton x) (t*b) at he
  rw [map_mul,map_mul] at he
  exact he

end Gauge

end
end ANNS.ChapterIV.SmoothCurve
