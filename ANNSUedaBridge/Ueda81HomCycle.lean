module

public import ANNSUedaBridge.Ueda81HomIso
public import ANNSUedaBridge.Ueda81Proposition

/-! # ANNS IV.8.1. The order defect on a conormal frame. -/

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

variable [T2Space X] (h : interior C = ∅) (ho : A.Order (n+1))

/-- The cocycle with values in Hom(I/I², I^(µ+1)/I^(µ+2)).
The value on a defining equation is computed below. -/
def homCycle (h : interior C = ∅) (ho : A.Order (n+1)) :
    Cycle (Graded.homSheaf C n) ((A.ueda h).patches C) :=
  ((transverseCycle h ho).push
    (Power.sheafIso A h (ho.mono (Nat.succ_pos _)) n).hom).push (Graded.comparisonMap C n)

theorem homCycle_class :
    (homCycle h ho).cohomology =
      Graded.onH C n (Power.comparison A h (ho.mono (Nat.succ_pos _)) n (uedaClass h ho)) := by
  rw [homCycle,Cycle.push_class,Cycle.push_class]
  rfl

/-- Reading the coefficient of (311) in the i-th frame recovers
the homomorphism itself, independently of the representative of f. -/
theorem homCycle_act (i j : J) (p : C)
    (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j)
    {f : Stalk p.val} (hf : A.Leading (i := i) (j := j) ⟨p.property,hi,hj⟩ (n+1) f) :
    (homCycle h ho).val i j p hi hj =
      Graded.act (Graded.term A p i hi n (Ideal.Quotient.mk _ f)) := by
  let y := transverseCycle h ho
  have ht : Power.Matches A n p (y.val i j p hi hj) := (y.regular i j).1 ⟨p,hi,hj⟩
  let a : Graded.Piece p n :=
    ⟨Power.toLayer A n p (y.val i j p hi hj),Power.mult_lower A p _ _ n _⟩
  have ea : a = Graded.term A p i hi n (Ideal.Quotient.mk _ f) := by
    apply Subtype.ext
    change Power.toLayer A n p (y.val i j p hi hj) = Power.mult A p i hi n _
    rw [Power.toLayer_at A h (ho.mono (Nat.succ_pos _)) p _ ht i hi,
      show y.val i j p hi hj ⟨i,hi⟩ = _ from transverse_value h ho i j p hi hj hf]
  rw [← ea]
  rfl

/-- On [wᵢ] the cocycle has value [Tᵢⱼ wⱼ − wᵢ]. The two terms are
truncated at order µ+1 before the map is read as an element of the layer. -/
theorem homCycle_value (i j : J) (p : C)
    (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j) :
    ((homCycle h ho).val i j p hi hj (Graded.basis A p i hi)).val =
      Ideal.Quotient.mk (ideal C p.val ^ (n+1+1+1))
        (scalar p.val (A.transition i j p.val) * germ A.toCover j p.val hj -
          germ A.toCover i p.val hi) := by
  obtain ⟨f,hf⟩ := A.exists_leading (i := i) (j := j) (x := p.val) ⟨p.property,hi,hj⟩ ho
  rw [homCycle_act h ho i j p hi hj hf,Graded.act_term]
  change Power.mult A p i hi (n+1) (Ideal.Quotient.mk _ f) = _
  rw [Power.mult_mk,mul_comm _ f]
  exact (Ideal.Quotient.eq.mpr hf).symm

end System

end
end ANNS.ChapterIV.SmoothCurve
