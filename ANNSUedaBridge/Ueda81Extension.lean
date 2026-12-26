module

public import ANNSUedaBridge.Ueda81Restriction

/-! # ANNS IV.8.1. A lift of the specified section gives equations with the same prescribed jet. -/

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

def Patch.restrict {p : C} (u : Patch s p) (U : Set X) (ho : IsOpen U) (hp : p.val ∈ U) :
    Patch s p where
  j := u.j
  V := u.V ∩ U
  op := u.op.inter ho
  mem := ⟨u.mem,hp⟩
  sub := inter_subset_left.trans u.sub
  f := u.f
  hol := u.hol.mono inter_subset_left
  zero x hx := u.zero x hx.1
  represents x hx := u.represents x ⟨hx.1,hx.2.1⟩

variable {L : Type} {Θ : Set X} {G : System C L Θ}

/-- Two realizations of the same lower jet in aligned frames agree
through order µ, even if the local lifts are unrelated. -/
theorem Represents.same {κ : L → K} (e : Represents s B ι)
    (t : D.DefiningJet (n+1)) (a : Represents t G (ι ∘ κ))
    (cut : t.cut = s) (sub : ∀ k, G.domain k ⊆ B.domain (κ k)) :
    B.SameJet G κ (n+1) := by
  subst s
  refine ⟨sub,?_,?_⟩
  · intro k x hx
    let p : C := ⟨x,hx.1⟩
    apply Ideal.Quotient.eq.mp
    exact (congrArg (lower p (n+1)) (a.value k p hx.2)).trans
      (e.value (κ k) p (sub k hx.2)).symm
  · intro i j x hx
    exact (a.transition i j x hx).trans
      (e.transition (κ i) (κ j) x ⟨sub i hx.1,sub j hx.2⟩).symm

variable [T2Space X] (hs : Smooth C) (hc : IsCompact C)

include hs hc in
theorem Represents.step_of_lift (e : Represents s B ι) (ht : s.Lifts) : B.OneStep (n+1) := by
  obtain ⟨t,cut⟩ := ht
  choose k hk using fun p : C => mem_iUnion.mp (B.covers p.property)
  choose F hf using fun p : C => patch_at hs hc t p (ι (k p)) (e.sub _ (hk p))
  let r : ∀ p : C, Patch t (id p) :=
    fun p => (F p).restrict (B.domain (k p)) (B.isOpen _) (hk p)
  have cov : C ⊆ ⋃ p,(r p).V :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(r ⟨x,hx⟩).mem⟩
  let G := asSystem (center := id) hs hc r cov
  have a : Represents t G (ι ∘ k) := by
    have q : (fun p => (r p).j) = ι ∘ k := funext hf
    rw [← q]
    exact asSystem_rep (center := id) hs hc r cov
  exact ⟨C,_,G,k,e.same t a cut (fun _ => inter_subset_right),a.order⟩

include hs hc in
theorem Represents.lift_iff (e : Represents s B ι) : s.Lifts ↔ B.OneStep (n+1) :=
  ⟨e.step_of_lift hs hc,e.lift_of_step⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
