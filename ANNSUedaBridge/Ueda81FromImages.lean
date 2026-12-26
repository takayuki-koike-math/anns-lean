module

public import ANNSUedaBridge.Ueda81ToImages

/-! # ANNS IV.8.1. Extending prescribed frame images to a map on sections. -/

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

namespace FlatData

open CategoryTheory.Limits Opposite
variable {U V W : Opens C} {D : FlatData C J}

namespace DefiningJet

variable (s : D.DefiningJet n)

def chooseIndex (D : FlatData C J) (p : C) : {i : J // p ∈ D.line.patches C i} :=
  ⟨_,(D.line.covers_patches D.cover p).choose_spec⟩

def atPoint (p : C) : D.Fiber p →+ R p (n+1) where
  toFun a := Ideal.Quotient.mk _ (a.val (chooseIndex D p)) *
    (s.image.part (chooseIndex D p).val).val ⟨p,(chooseIndex D p).property⟩
  map_zero' := by
    change Ideal.Quotient.mk (ideal C p.val ^ (n+1+1)) 0 * _ = 0
    rw [map_zero,zero_mul]
  map_add' a b := by
    change Ideal.Quotient.mk (ideal C p.val ^ (n+1+1))
      (a.val (chooseIndex D p) + b.val (chooseIndex D p)) * _ = _
    rw [map_add,add_mul]

theorem atPoint_value (p : C) (a : D.Fiber p) (i : J)
    (hi : p ∈ D.line.patches C i) :
    s.atPoint p a = Ideal.Quotient.mk _ (a.val ⟨i,hi⟩) *
      (s.image.part i).val ⟨p,hi⟩ := by
  let j := chooseIndex D p
  change Ideal.Quotient.mk _ (a.val ⟨j.val,j.property⟩) *
    (s.image.part j.val).val ⟨p,j.property⟩ = _
  rw [a.property i j.val hi j.property,map_mul,mul_assoc,s.image.eqn i j.val p hi j.property]

theorem atPoint_regular (a : D.extension.group V) :
    (idealJets C n).pred (U := V) (fun p => s.atPoint p.val (a.val p)) := by
  refine ⟨?_,?_⟩
  · apply (jets C (n+1)).locality
    intro p
    obtain ⟨i,hi⟩ := D.line.covers_patches D.cover p.val
    let W := V ⊓ D.line.patches C i
    let b : D.extension.group W := D.extension.resHom (homOfLE inf_le_left) a
    let z := D.component b i inf_le_right
    let t : S W (n+1) := restriction C (n+1) (homOfLE inf_le_right) (s.image.part i)
    refine ⟨W,⟨p.property,hi⟩,homOfLE inf_le_left,?_⟩
    have he : (fun q : W => s.atPoint q.val (a.val ⟨q.val,q.property.1⟩)) =
        (scalarJet z (n+1) * t).val :=
      funext fun q => s.atPoint_value _ _ i q.property.2
    change (jets C (n+1)).pred (U := W) (fun q => s.atPoint q.val (a.val ⟨q.val,q.property.1⟩))
    rw [he]
    exact (scalarJet z (n+1) * t).property
  · intro p
    obtain ⟨i,hi⟩ := D.line.covers_patches D.cover p.val
    change pointTruncate (E := ℂ × ℂ) C (Nat.zero_le (n+1)) p.val
      (s.atPoint p.val (a.val p)) = 0
    rw [s.atPoint_value _ _ i hi,map_mul,s.vanishes,mul_zero]

end DefiningJet

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
