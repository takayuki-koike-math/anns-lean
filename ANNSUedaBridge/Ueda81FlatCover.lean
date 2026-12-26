module

public import ANNSUedaBridge.Ueda81Realization

/-! # ANNS IV.8.1. The same frame law on cover sections and local equations. -/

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
variable {D : FlatData C J}

/-- The ambient cover of the local lifts is subordinate to the cover
of the unitary frame, and uses exactly its transitions. -/
structure Over (D : FlatData C J) (B : System C K Ψ) (ι : K → J) : Prop where
  sub : ∀ i, B.domain i ⊆ D.V (ι i)
  transition : ∀ i j x, x ∈ B.domain i ∩ B.domain j →
    B.transition i j x = D.line.g (ι i) (ι j) x

theorem Represents.over {s : D.DefiningJet n} (e : Represents s B ι) : Over D B ι :=
  ⟨e.sub,e.transition⟩

namespace Over
variable (d : Over D B ι)

def pick (B : System C K Ψ) (p : C) := (mem_iUnion.mp (B.covers p.property)).choose

theorem picked (B : System C K Ψ) (p : C) : p.val ∈ B.domain (pick B p) :=
  (mem_iUnion.mp (B.covers p.property)).choose_spec

/-- Frame i, evaluation at p, using a local lift k meeting p. -/
def entry (d : Over D B ι) (m : ℕ) (i : J) (p : C) (hi : p ∈ D.line.patches C i)
    (k : K) (hk : p.val ∈ B.domain k) : R p m :=
  Ideal.Quotient.mk _ (D.line.coefficient i (ι k) p.val ⟨hi,d.sub k hk⟩ *
    germ B.toCover k p.val hk)

variable [T2Space X] (hb : B.Order m)

include hb in
theorem consistent (i : J) (p : C) (hi : p ∈ D.line.patches C i)
    (k l : K) (hk : p.val ∈ B.domain k) (hl : p.val ∈ B.domain l) :
    d.entry m i p hi k hk = d.entry m i p hi l hl := by
  have e := Ideal.Quotient.eq.mpr (hb k l p.val ⟨p.property,hk,hl⟩)
  rw [d.transition k l p.val ⟨hk,hl⟩,← D.coefficient (ι k) (ι l) p.val
    ⟨d.sub k hk,d.sub l hl⟩] at e
  unfold entry
  rw [map_mul,← e,← map_mul,← mul_assoc,D.line.coefficient_law i (ι k) (ι l) p.val
    ⟨⟨hi,d.sub k hk⟩,d.sub l hl⟩]

end Over
end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
