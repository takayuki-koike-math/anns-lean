module

public import ANNSUedaBridge.Ueda81Isomorphism
public import ANNSUedaBridge.Ueda81HomTheorem

/-! # ANNS IV.8.1. The obstruction and its lifting criterion for linear sheaf maps. -/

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

namespace DefiningMap

variable [T2Space X] (hs : Smooth C) (hc : IsCompact C) (F : D.DefiningMap n)

/-- The obstruction for a specified morphism φ of order µ=n+1. -/
def ueda (hs : Smooth C) (hc : IsCompact C) (F : D.DefiningMap n) :
    (Graded.homSheaf C n).HOne := uedaClassHom hs hc F.toJet

theorem ueda_eq (e : Represents F.toJet B ι) :
    F.ueda hs hc = (homCycle (empty hs hc) e.order).cohomology :=
  uedaClassHom_eq hs hc e

theorem ueda_zero_iff : F.ueda hs hc = 0 ↔
    ∃ G : D.DefiningMap (n+1), G.hom ≫ down C (Nat.le_succ n) = F.hom :=
  (uedaClassHom_zero hs hc F.toJet).trans F.lift_iff

/-- IV.8.1. In codimension one on a surface the class in derived H¹ of
the Hom sheaf is computed by every choice of holomorphic representatives.
Vanishing is equivalent to lifting the prescribed morphism itself through
the natural map between the two ideal quotients. -/
theorem proposition_8_1 :
    ∃! u : (Graded.homSheaf C n).HOne,
      (∀ {K : Type} {Ψ : Set X} (B : System C K Ψ) (ι : K → J)
        (e : Represents F.toJet B ι), u = (homCycle (empty hs hc) e.order).cohomology) ∧
      (u = 0 ↔ ∃ G : D.DefiningMap (n+1), G.hom ≫ down C (Nat.le_succ n) = F.hom) := by
  refine ⟨F.ueda hs hc,⟨fun _ _ e => F.ueda_eq hs hc e,F.ueda_zero_iff hs hc⟩,?_⟩
  intro v hv
  obtain ⟨_,B,ι,e⟩ := exists_representation hs hc F.toJet
  exact (hv.1 B ι e).trans (F.ueda_eq hs hc e).symm

end DefiningMap

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
