module

public import ANNSUedaBridge.Ueda81HomLocal

/-! # ANNS IV.8.1. Canonical identification of the Hom coefficient sheaf and derived H¹. -/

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

namespace Graded

variable (A) (h : interior C = ∅)

include A h in
theorem bijective (n : ℕ) (V : Opens C) : Bijective (multiply V n) := by
  constructor
  · intro a b e
    apply Subtype.ext
    funext p
    let i := Power.index A p.val
    have he := congrArg (fun z : (homSheaf C n).group V => z.val p) e
    have ha : act (germAt a p) = act (germAt b p) := he
    exact congrArg Subtype.val (act_injective A p.val i.val i.property h n ha)
  intro F
  have ex (p : V) : ∃ v : Piece p.val n,act v = F.val p := by
    let i := Power.index A p.val
    let w := F.val p (basis A p.val i.val i.property)
    obtain ⟨f,hf⟩ := Power.mult_surj A p.val i.val i.property w.val w.property
    exact ⟨term A p.val i.val i.property n f,
      act_of_image A p.val i.val i.property (F.val p) f hf⟩
  choose a e using ex
  have reg : (degree C n).pred (U := V) (fun p => (a p).val) := by
    apply (degree C n).locality
    intro p
    let i := Power.index A p.val
    exact ⟨V ⊓ A.W i.val,⟨p.property,i.property⟩,homOfLE inf_le_left,
      regular_on A h F a e i.val inf_le_left inf_le_right⟩
  exact ⟨⟨_,reg⟩,Subtype.ext (funext e)⟩

/-- The forward map is canonical multiplication. A chart system proves
invertibility and does not enter the definition of the forward map. -/
def sheafIso (A : System C J Ω) (h : interior C = ∅) (n : ℕ) :
    (degree C n).sheaf ≅ (homSheaf C n).sheaf := by
  let f := comparisonMap C n
  have : ∀ V, IsIso (f.hom.app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective A h n V.unop)
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  exact ObjectProperty.isoMk _ (asIso f.hom)

def comparison (A : System C J Ω) (h : interior C = ∅) (n : ℕ) :
    (degree C n).HOne ≃+ (homSheaf C n).HOne :=
  Coeff.cohomologyIso (sheafIso A h n)

def onH (C : Set X) (n : ℕ) : (degree C n).HOne →+ (homSheaf C n).HOne :=
  Sheaf.H.map (comparisonMap C n) 1

theorem comparison_apply (u : (degree C n).HOne) :
    comparison A h n u = onH C n u := rfl

include A h in
theorem onH_zero (u : (degree C n).HOne) : onH C n u = 0 ↔ u = 0 := by
  rw [← comparison_apply A h u]
  exact (comparison A h n).map_eq_zero_iff

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
