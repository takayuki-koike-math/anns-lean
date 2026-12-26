module

public import ANNSUedaBridge.Ueda81Ratio

/-! # ANNS IV.8.1. Lift the specified system, keeping every earlier coefficient. -/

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

theorem oneStep_of_lift (hl : (orderFrame h ho).Lifts) : A.OneStep (n+1) := by
  obtain ⟨t,ht,he⟩ := hl
  obtain ⟨L,hl⟩ := t.lifts (t.nonvanishing ht) A.covers
  have hg : L.Glues (A.ueda h) (n+1) := by
    intro i j x hx
    apply Ideal.Quotient.eq.mp
    rw [map_mul,hl i x ⟨hx.1,hx.2.1⟩,hl j x ⟨hx.1,hx.2.2⟩]
    exact t.eqn (L.ι i) (L.ι j) ⟨x,hx.1⟩ (L.sub i hx.2.1) (L.sub j hx.2.2)
  refine ⟨C,_,A.adjustedSystem L,L.ι,⟨L.sub,?_,fun _ _ _ _ => rfl⟩,
    A.adjusted_order L h hg⟩
  intro i x hx
  apply (jet_iff_ratio h (A := A) (B := A.adjustedSystem L) (i := L.ι i)
    (j := i) (L.sub i hx.2) hx (L.entry i x hx.2) (A.adjusted_factor L i x hx.2) n).mpr
  let p : C := ⟨x,hx.1⟩
  have e := congrArg (fun u : (A.ueda h).JetSection C n =>
    (u.part (L.ι i)).val ⟨p,L.sub i hx.2⟩) he
  exact (congrArg (lower p n) (hl i x hx)).trans e

theorem oneStep_of_conormal_zero
    (hz : (conormalCycle h ho).cohomology = 0) : A.OneStep (n+1) :=
  oneStep_of_lift h ho ((conormalCycle_zero h ho).mp hz)

end System

end
end ANNS.ChapterIV.SmoothCurve
