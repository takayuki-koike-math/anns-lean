module

public import ANNSUedaBridge.Ueda81Complete
public import ANNSUedaBridge.Ueda81Extension

/-! # ANNS IV.8.1. Independence for unrestricted choices of the local lifts of the same morphism. -/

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
    {L : Type} {Θ : Set X} {G : System C L Θ} {τ : L → J}

theorem Represents.matching (e : Represents s B ι) (a : Represents s G τ)
    {κ : L → K} (label : ∀ j, ι (κ j) = τ j)
    (sub : ∀ j, G.domain j ⊆ B.domain (κ j)) : B.SameJet G κ (n+1) := by
  have q : ι ∘ κ = τ := funext label
  subst τ
  refine ⟨sub,?_,?_⟩
  · intro i x hx
    apply Ideal.Quotient.eq.mp
    exact (a.value i ⟨x,hx.1⟩ hx.2).trans (e.value (κ i) ⟨x,hx.1⟩ (sub i hx.2)).symm
  · intro i j x hx
    exact (a.transition i j x hx).trans
      (e.transition _ _ x ⟨sub i hx.1,sub j hx.2⟩).symm

def Represents.patch (e : Represents s B ι) (p : C) (i : K) (hi : p.val ∈ B.domain i) :
    Patch s p where
  j := ι i
  V := B.domain i
  op := B.isOpen i
  mem := hi
  sub := e.sub i
  f := B.coord i
  hol := B.holomorphic i
  zero := B.zero_iff i
  represents x hx := e.value i ⟨x,hx.1⟩ hx.2

variable [T2Space X] (hs : Smooth C) (hc : IsCompact C)

include hs hc in
theorem Full.shared (full : Full D B ι) (e : Represents s B ι) (a : Represents s G τ) :
    ∃ (W : Set X) (H : System C C W) (k : C → K) (l : C → L),
      B.SameJet H k (n+1) ∧ G.SameJet H l (n+1) := by
  choose l hl using fun p : C => mem_iUnion.mp (G.covers p.property)
  choose k hk label using fun p : C => full p (τ (l p)) (a.sub _ (hl p))
  let F : ∀ p : C, Patch s (id p) :=
    fun p => (a.patch p (l p) (hl p)).restrict (B.domain (k p)) (B.isOpen _) (hk p)
  have cov : C ⊆ ⋃ p,(F p).V :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(F ⟨x,hx⟩).mem⟩
  have r := asSystem_rep (center := id) hs hc F cov
  exact ⟨_,_,k,l,e.matching r label (fun _ => inter_subset_right),
    a.matching r (fun _ => rfl) (fun _ => inter_subset_left)⟩

theorem Full.equal (full : Full D B ι) (e : Represents s B ι) (a : Represents s G τ) :
    uedaObs (empty hs hc) e.order = uedaObs (empty hs hc) a.order := by
  obtain ⟨_,_,_,_,b,g⟩ := full.shared hs hc e a
  exact (b.obstruction_eq _ e.order).trans (g.obstruction_eq _ a.order).symm

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
