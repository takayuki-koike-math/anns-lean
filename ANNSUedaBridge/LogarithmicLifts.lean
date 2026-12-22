module

public import ANNSUedaBridge.LogarithmicPower

/-! # ANNS IV.6.10. Local lifts of jets, their units and the last ideal layer. -/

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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

theorem lift_jets (C : Set X) (n : ℕ) :
    Coeff.LocalLift (convergent C) (jets C n) (projection n) := by
  intro V a p
  let t : S V n := ⟨a.val,a.property⟩
  obtain ⟨r⟩ := t.exists_nearRepresentative p
  let D : Opens X := ⟨r.domain,r.isOpen⟩
  have e : Realization.cut C D ≤ V :=
    fun q h => r.trace_subset q.val ⟨q.property,h⟩
  refine ⟨_,r.point_mem,e,(additive C).trace D (sectionOf _ r.func r.holomorphic),?_⟩
  intro q
  exact r.represents q.val.val ⟨q.val.property,q.property⟩

theorem lift_layer (C : Set X) (n : ℕ) :
    Coeff.LocalLift (power C n) (degree C n) (projection (n+1)) := by
  intro V a p
  obtain ⟨W,hp,j,b,hb⟩ := lift_jets C (n+1) ⟨a.val,a.property.1⟩ p
  refine ⟨W,hp,j,⟨b.val,power_iff.mpr ⟨b.property,?_⟩⟩,hb⟩
  intro q
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (congrArg (lower q.val n) (hb q)).trans (a.property.2 ⟨q.val,j q.property⟩)

theorem lift_units (C : Set X) (n : ℕ) :
    Coeff.LocalLift (along C) (jetUnits C n) (fun p : C => jet p n) := by
  intro V a p
  obtain ⟨r⟩ := (toUnit a).val.exists_nearRepresentative p
  have hn : r.func p.val.val ≠ 0 := by
    have e := ((toUnit a).isUnit.map ((pointValue (E := ℂ × ℂ) C n p.val).comp
      (evaluation C n V p))).ne_zero
    exact fun h => e ((congrArg (pointValue (E := ℂ × ℂ) C n p.val)
      (r.represents _ ⟨p.val.property,r.point_mem⟩).symm).trans h)
  let D : Opens X := ⟨r.domain ∩ r.func ⁻¹' ({0} : Set ℂ)ᶜ,
    r.holomorphic.continuousOn.isOpen_inter_preimage r.isOpen isClosed_singleton.isOpen_compl⟩
  have e : Realization.cut C D ≤ V :=
    fun q h => r.trace_subset q.val ⟨q.property,h.1⟩
  let g := unitOf D r.func (r.holomorphic.mono inter_subset_left) (fun _ h => h.2)
  refine ⟨Realization.cut C D,⟨r.point_mem,hn⟩,e,(multiplicative C).trace D g,?_⟩
  intro q
  exact Additive.toMul.injective
    (Units.ext (r.represents _ ⟨q.val.property,q.property.1⟩))

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
