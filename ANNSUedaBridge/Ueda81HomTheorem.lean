module

public import ANNSUedaBridge.Ueda81HomCycle
public import ANNSUedaBridge.Ueda81Cohomology

/-! # ANNS IV.8.1. Vanishing for a fixed system with values in the Hom sheaf. -/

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

variable [T2Space X] {D : FlatData C J} (hs : Smooth C) (hc : IsCompact C)
    (s : D.DefiningJet n)

/-- H¹ of Hom(I/I², I^(µ+1)/I^(µ+2)), computed by a change of
coefficient sheaves from the intrinsic layer. -/
def uedaClassHom (hs : Smooth C) (hc : IsCompact C) (s : D.DefiningJet n) :
    (Graded.homSheaf C n).HOne :=
  Graded.onH C n (obstruction hs hc s)

theorem uedaClassHom_eq {s : D.DefiningJet n} (e : Represents s B ι) :
    uedaClassHom hs hc s = (homCycle (empty hs hc) e.order).cohomology := by
  rw [uedaClassHom,homCycle_class,obstruction_eq hs hc e]

theorem uedaClassHom_zero :
    uedaClassHom hs hc s = 0 ↔ ∃ t : D.DefiningJet (n+1),t.cut = s := by
  obtain ⟨_,B,_,_⟩ := exists_representation hs hc s
  rw [uedaClassHom,Graded.onH_zero B (empty hs hc)]
  exact obstruction_zero_iff hs hc s

/-- The class is computed by the difference of the lifted frame images on
every realization. A lift must restrict to the original system itself. -/
theorem proposition_8_1_hom :
    ∃! u : (Graded.homSheaf C n).HOne,
      (∀ {K : Type} {Ψ : Set X} (B : System C K Ψ) (ι : K → J)
        (e : Represents s B ι),u = (homCycle (empty hs hc) e.order).cohomology) ∧
      (u = 0 ↔ ∃ t : D.DefiningJet (n+1),t.cut = s) := by
  refine ⟨uedaClassHom hs hc s,⟨fun _ _ e => uedaClassHom_eq hs hc e,
    uedaClassHom_zero hs hc s⟩,?_⟩
  intro v hv
  obtain ⟨_,B,ι,e⟩ := exists_representation hs hc s
  exact (hv.1 B ι e).trans (uedaClassHom_eq hs hc e).symm

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
