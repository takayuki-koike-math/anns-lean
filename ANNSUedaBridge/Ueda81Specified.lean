module

public import ANNSUedaBridge.OrderLeading
public import ANNSUedaBridge.JetLiftSystem
public import ANNSUeda.RegularCurve

/-! # ANNS IV.8.1. Equality of a prescribed defining jet in the flat frames on a refinement. -/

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

/-- The flat comparison is pulled back and the two images of each frame agree
modulo J^(m+1). A section of the quotient sheaf is tested on stalks. -/
structure SameJet (A : System C J Ω) (B : System C K Ψ) (ι : K → J) (m : ℕ) : Prop where
  sub : ∀ i, B.domain i ⊆ A.domain (ι i)
  jet : ∀ i x (hx : x ∈ C ∩ B.domain i),
    germ B.toCover i x hx.2 - germ A.toCover (ι i) x (sub i hx.2) ∈ ideal C x ^ (m+1)
  transition : ∀ i j x, x ∈ B.domain i ∩ B.domain j →
    B.transition i j x = A.transition (ι i) (ι j) x

/-- The (m+1)-st system has to reduce to the *given* m-th system. -/
def OneStep (A : System C J Ω) (m : ℕ) : Prop :=
  ∃ (K : Type) (Ψ : Set X) (B : System C K Ψ) (ι : K → J),
    A.SameJet B ι m ∧ B.Order (m+1)

theorem SameJet.matches (e : A.SameJet B ι m) (hm : 1 ≤ m) :
    A.Matches B ι :=
  ⟨e.sub,fun i x h => Ideal.pow_le_pow_right (Nat.succ_le_succ hm) (e.jet i x h),e.transition⟩

theorem sameJet_one : A.SameJet B ι 1 ↔ A.Matches B ι :=
  ⟨fun e => e.matches le_rfl,fun e => ⟨e.sub,e.first,e.transition⟩⟩

theorem oneStep_one : A.OneStep 1 ↔ A.Attains 2 := by
  simp only [OneStep,Attains,sameJet_one]

theorem SameJet.germ_eq (e : A.SameJet B ι m) (i : K) (x : X)
    (hx : x ∈ C ∩ B.domain i) :
    Ideal.Quotient.mk (ideal C x ^ (m+1)) (germ B.toCover i x hx.2) =
      Ideal.Quotient.mk _ (germ A.toCover (ι i) x (e.sub i hx.2)) :=
  Ideal.Quotient.eq.mpr (e.jet i x hx)

theorem SameJet.refl (A : System C J Ω) (m : ℕ) : A.SameJet A id m :=
  ⟨fun _ => Subset.rfl,fun _ _ _ => by simp,fun _ _ _ _ => rfl⟩

theorem SameJet.trans {L : Type} {Θ : Set X} {D : System C L Θ} {κ : L → K}
    (e : A.SameJet B ι m) (d : B.SameJet D κ m) : A.SameJet D (ι ∘ κ) m := by
  refine ⟨fun i => (d.sub i).trans (e.sub _),?_,?_⟩
  · intro i x hx
    have eq := (d.germ_eq i x hx).trans (e.germ_eq (κ i) x ⟨hx.1,d.sub i hx.2⟩)
    exact Ideal.Quotient.eq.mp eq
  · intro i j x h
    exact (d.transition i j x h).trans (e.transition _ _ x ⟨d.sub i h.1,d.sub j h.2⟩)

end System

end
end ANNS.ChapterIV.SmoothCurve
