module

public import ANNSUedaBridge.Ueda81Assembly
public import ANNSUedaBridge.Ueda81Proposition

/-! # ANNS IV.8.1. The assembled next system is an actual lift of the original map. -/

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

variable {D : FlatData C J} {s : D.DefiningJet n}
    {L : Type} {Θ : Set X} {G : System C L Θ} {κ : L → K}

/-- A lift on a refinement that keeps all coefficients through µ
pulls back the original identification on the entire cover. -/
theorem Represents.refined (e : Represents s B ι) (a : B.SameJet G κ (n+1)) : Over D G (ι ∘ κ) where
  sub i := (a.sub i).trans (e.sub _)
  transition i j x hx := (a.transition i j x hx).trans
    (e.transition _ _ x ⟨a.sub i hx.1,a.sub j hx.2⟩)

variable [T2Space X]

theorem Represents.restrict (e : Represents s B ι) (a : B.SameJet G κ (n+1))
    (hg : G.Order (n+1+1)) :
    ((e.refined a).assemble hg).cut (Nat.le_succ (n+1)) = s.image := by
  apply Line.JetSection.ext
  intro i
  apply Subtype.ext
  funext q
  let d := e.refined a
  let p : C := q.val
  obtain ⟨k,hk⟩ := mem_iUnion.mp (G.covers p.property)
  have eq := d.assemble_val hg i p q.property k hk
  have cut := congrArg (lower p (n+1)) eq
  refine cut.trans ?_
  change Ideal.Quotient.mk (ideal C p.val ^ (n+1+1))
    (D.line.coefficient i (ι (κ k)) p.val ⟨q.property,d.sub k hk⟩ *
      germ G.toCover k p.val hk) = _
  rw [map_mul,a.germ_eq k p.val ⟨p.property,hk⟩,e.value (κ k) p (a.sub k hk)]
  exact (s.image.eqn i (ι (κ k)) p q.property (d.sub k hk)).symm

theorem Represents.lift_of_step (e : Represents s B ι) (h : B.OneStep (n+1)) : s.Lifts := by
  obtain ⟨L,Θ,G,κ,a,hg⟩ := h
  let u := (e.refined a).assemble hg
  have cut : u.cut (Nat.le_succ (n+1)) = s.image := e.restrict a hg
  have first : u.cut (Nat.succ_pos (n+1)) = D.first := by
    rw [← s.first_eq,← cut,Line.JetSection.cut_comp]
  exact ⟨⟨u,first⟩,Subtype.ext cut⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
