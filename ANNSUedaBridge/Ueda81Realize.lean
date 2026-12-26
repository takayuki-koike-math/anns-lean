module

public import ANNSUedaBridge.Ueda81FromImages

/-! # ANNS IV.8.1. Realization by an ambient-linear sheaf map. -/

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

/-- An ambient-linear morphism on all opens of C, prescribed on every
local frame and with values in the ideal quotient. -/
def realize : D.LinearSystem n where
  hom := D.extension.map (idealJets C n) s.atPoint
    (fun {V} {a} ha => s.atPoint_regular (V := V) ⟨a,ha⟩)
  linear V a b := by
    apply Subtype.ext
    funext p
    change s.atPoint p.val (D.scaleAt p.val (a.val p) (b.val p)) =
      Ideal.Quotient.mk _ (a.val p) * s.atPoint p.val (b.val p)
    obtain ⟨i,hi⟩ := D.line.covers_patches D.cover p.val
    rw [s.atPoint_value _ _ i hi,s.atPoint_value _ (b.val p) i hi]
    change Ideal.Quotient.mk _ (a.val p * (b.val p).val ⟨i,hi⟩) * _ = _
    rw [map_mul,mul_assoc]

theorem realize_images : s.realize.images = s.image := by
  apply Line.JetSection.ext
  intro i
  apply Subtype.ext
  funext p
  change s.atPoint p.val (D.frameAt i p.val p.property) = (s.image.part i).val p
  rw [s.atPoint_value _ _ i p.property,D.frame_self,map_one,one_mul]

theorem realize_cut (t : D.DefiningJet (n+1)) :
    t.realize.cut (Nat.le_succ n) = t.cut.realize := by
  apply LinearSystem.images_injective
  rw [LinearSystem.images_cut,realize_images,realize_images]
  rfl

end DefiningJet

def firstJet (D : FlatData C J) : D.DefiningJet 0 :=
  ⟨D.first,Line.JetSection.cut_refl D.first⟩

def firstMorphism (D : FlatData C J) : D.LinearSystem 0 := D.firstJet.realize

theorem firstMorphism_images (D : FlatData C J) : D.firstMorphism.images = D.first :=
  DefiningJet.realize_images D.firstJet

theorem DefiningJet.reduction (s : D.DefiningJet n) :
    s.realize.cut (Nat.zero_le n) = D.firstMorphism := by
  apply LinearSystem.images_injective
  rw [LinearSystem.images_cut,DefiningJet.realize_images,firstMorphism_images]
  exact s.first_eq

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
