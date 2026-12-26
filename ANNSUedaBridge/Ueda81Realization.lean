module

public import ANNSUedaBridge.Ueda81LocalLift

/-! # ANNS IV.8.1. Realize maps of quotient sheaves on honest ambient neighborhoods. -/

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

/-- Local lifts with specified frame indices, without any order condition. -/
structure Represents (s : D.DefiningJet n) (B : System C K Ψ) (ι : K → J) : Prop where
  sub : ∀ i, B.domain i ⊆ D.V (ι i)
  transition : ∀ i j x, x ∈ B.domain i ∩ B.domain j →
    B.transition i j x = D.line.g (ι i) (ι j) x
  value : ∀ i (p : C) (hi : p.val ∈ B.domain i),
    Ideal.Quotient.mk (ideal C p.val ^ (n+1+1)) (germ B.toCover i p.val hi) =
      (s.image.part (ι i)).val ⟨p,sub i hi⟩

variable [T2Space X] {s : D.DefiningJet n}

theorem Represents.order (e : Represents s B ι) : B.Order (n+1) := by
  intro i j x hx
  apply Ideal.Quotient.eq.mp
  let p : C := ⟨x,hx.1⟩
  rw [e.transition i j x hx.2,map_mul,e.value j p hx.2.2,e.value i p hx.2.1]
  have a := s.image.eqn (ι i) (ι j) p (e.sub i hx.2.1) (e.sub j hx.2.2)
  rw [D.coefficient] at a
  exact a.symm

variable (hs : Smooth C) (hc : IsCompact C) {center : I → C}

/-- The index may be chosen on each patch, including after a refinement. -/
def asSystem (hs : Smooth C) (hc : IsCompact C) (F : ∀ i : I,Patch s (center i)) (cov : C ⊆ ⋃ i,(F i).V) :
    System C I (⋃ i, (F i).V) where
  ambient_isOpen := isOpen_iUnion (fun p => (F p).op)
  domain p := (F p).V
  isOpen p := (F p).op
  subordinate := subset_iUnion _
  covers := cov
  coord p := (F p).f
  holomorphic p := (F p).hol
  zero_iff p := (F p).zero
  generates p x hx := s.generates ⟨x,hx.1⟩ hs hc (F p).j ((F p).sub hx.2)
    _ ((F p).represents x hx)
  transition p q := D.line.g (F p).j (F q).j
  locally_constant p q := (D.locally_constant _ _).comp_continuous
    (continuous_inclusion (inter_subset_inter (F p).sub (F q).sub))
  unit_norm p q x hx := D.unit_norm _ _ x ⟨(F p).sub hx.1,(F q).sub hx.2⟩
  cocycle p q r x hx := D.line.law _ _ _ x
    ⟨⟨(F p).sub hx.1.1,(F q).sub hx.1.2⟩,(F r).sub hx.2⟩

theorem asSystem_rep (F : ∀ i : I,Patch s (center i)) (cov : C ⊆ ⋃ i,(F i).V) :
    Represents s (asSystem hs hc F cov) (fun p => (F p).j) :=
  ⟨fun p => (F p).sub,fun _ _ _ _ => rfl,fun p x h => (F p).represents x.val ⟨x.property,h⟩⟩

include hs hc in
theorem exists_representation (s : D.DefiningJet n) :
    ∃ (Ψ : Set X) (B : System C C Ψ) (ι : C → J), Represents s B ι := by
  let F : ∀ p : C,Patch s (id p) := fun p => (patch_exists hs hc s p).some
  have cov : C ⊆ ⋃ i,(F i).V := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,(F ⟨x,hx⟩).mem⟩
  exact ⟨_,_,_,asSystem_rep (center := id) hs hc F cov⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
