module

public import ANNSUedaBridge.Ueda81LiftChart

/-! # ANNS IV.8.1. A cover carrying the actual prescribed local lifts. -/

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
variable {D : FlatData C J} {F : D.DefiningMap n}
    {V W T : Opens C} {U : I → Opens C}


/-- Every local lift on U is represented at every point. Identical
indices on C need not refer to the same ambient frame. -/
structure Realizes (L : ∀ i,LiftOn F (U i)) (B : System C K Ψ) (ι : K → J)
    (π : K → I) extends Represents F.toJet B ι where
  le : ∀ k, B.W k ≤ U (π k)
  hits : ∀ i (p : C), p ∈ U i → ∃ k, p ∈ B.W k ∧ π k = i
  top : ∀ k (p : B.W k),
    ((L (π k)).app (le k) (D.localFrame (ι k) (fun _ hx => sub k hx))).val p =
      Ideal.Quotient.mk _ (germ B.toCover k p.val p.property)

theorem realizes_exists [T2Space X] (hs : Smooth C) (hc : IsCompact C)
    (hu : iSup U = ⊤) (L : ∀ i,LiftOn F (U i)) :
    ∃ (K : Type) (Ψ : Set X) (B : System C K Ψ) (ι : K → J) (π : K → I),
      Realizes L B ι π := by
  let K := Σ i, U i
  let center : K → C := fun k => k.2.val
  have h (k : K) : ∃ u : Patch F.toJet (center k),TraceLift (L k.1) u :=
    trace_exists hs hc (L k.1) k.2
  choose f sub top using h
  have cov : C ⊆ ⋃ k,(f k).V := by
    intro x hx
    let p : C := ⟨x,hx⟩
    have hp : p ∈ iSup U := by rw [hu];exact trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hp
    exact mem_iUnion.mpr ⟨⟨i,p,hi⟩,(f ⟨i,p,hi⟩).mem⟩
  let B := asSystem (center := center) hs hc f cov
  refine ⟨K,_,B,fun k => (f k).j,fun k => k.1,asSystem_rep (center := center) hs hc f cov,
    sub,?_,top⟩
  exact fun i p hp => ⟨⟨i,p,hp⟩,(f ⟨i,p,hp⟩).mem,rfl⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
