module

public import ANNSUedaBridge.Ueda81Realization
public import ANNSUedaBridge.Ueda81Proposition

/-! # ANNS IV.8.1. Local lifts meeting every prescribed frame and point. -/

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

/-- Enough charts to compare the class with lifts chosen in any flat frame. -/
def Full (D : FlatData C J) (B : System C K Ψ) (ι : K → J) : Prop :=
  ∀ (p : C) (i : J), p.val ∈ D.V i → ∃ k : K, p.val ∈ B.domain k ∧ ι k = i

variable [T2Space X] (hs : Smooth C) (hc : IsCompact C)

include hs hc in
theorem full_exists (s : D.DefiningJet n) :
    ∃ (K : Type) (Ψ : Set X) (B : System C K Ψ) (ι : K → J),
      Represents s B ι ∧ Full D B ι := by
  let T := Σ i, D.line.patches C i
  let center : T → C := fun k => k.2.val
  have atp (k : T) : ∃ z : Patch s (center k), z.j = k.1 :=
    patch_at hs hc s _ _ k.2.property
  choose F e using atp
  have hv (p : C) (i : J) (hi : p.val ∈ D.V i) :
      ∃ k : T, p.val ∈ (F k).V ∧ (F k).j = i :=
    ⟨⟨i,p,hi⟩,(F ⟨i,p,hi⟩).mem,e _⟩
  have cov : C ⊆ ⋃ k,(F k).V := by
    intro x hx
    obtain ⟨i,hi⟩ := D.line.covers_patches D.cover ⟨x,hx⟩
    obtain ⟨k,hk,_⟩ := hv ⟨x,hx⟩ i hi
    exact mem_iUnion.mpr ⟨k,hk⟩
  exact ⟨T,_,_,_,asSystem_rep (center := center) hs hc F cov,hv⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
