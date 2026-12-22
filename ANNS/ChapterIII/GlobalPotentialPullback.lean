module

public import ANNS.ChapterIII.AdmissibleComposition
public import ANNS.ChapterIII.ComplexSubmanifold

/-! # ANNS III.2.100. Gluing the pullback and restriction to a complex submanifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

variable {P Q : Data B} {D : Opens Y}

variable {T : Global B} {R : Global A}

def Pull (F : X → Y) (T : Global B) (R : Global A) : Prop :=
  ∃ (hF : A.Regular B F) (P : Data B) (hp : Admissible F P),
    T = P.toGlobal ∧ R = (compose hF P hp).toGlobal

theorem Pull.eq (hr : Pull F T R) (hF : A.Regular B F) (hp : Admissible F P)
    (he : T = P.toGlobal) : R = (compose hF P hp).toGlobal := by
  obtain ⟨_,Q,hq,h,h'⟩ := hr
  exact h'.trans (compose_eq hF hq hp (h.symm.trans he))

theorem Pull.unique {R' : Global A} (hr : Pull F T R) (hr' : Pull F T R') : R = R' := by
  obtain ⟨hF,P,hp,rfl,rfl⟩ := hr'
  exact hr.eq hF hp rfl

theorem Pull.admissible (hr : Pull F T R) (he : T = P.toGlobal) : Admissible F P := by
  obtain ⟨hF,Q,hq,h,_⟩ := hr
  exact (admissible_iff hF (h.symm.trans he)).mp hq

theorem remark_2_100 (hF : A.Regular B F) (P : Data B) :
    (∃! R : Global A,Pull F P.toGlobal R) ↔ Admissible F P := by
  constructor
  · rintro ⟨_,hr,_⟩
    exact hr.admissible rfl
  intro hp
  have ht : Pull F P.toGlobal (compose hF P hp).toGlobal := ⟨hF,P,hp,rfl,rfl⟩
  exact ⟨_,ht,fun _ h ↦ h.unique ht⟩

theorem restriction {S : Set Y} (h : IsSubmanifold B S) (P : Data B) :
    (∃! R : Global h.atlas,Pull (Subtype.val : S → Y) P.toGlobal R) ↔
      Admissible (Subtype.val : S → Y) P :=
  remark_2_100 h.inclusion P

theorem identity (R : Global A) : Pull id R R := by
  induction R using Quotient.inductionOn with
  | _ P =>
    have hd : Admissible id P := fun p ↦ (valid_iff (P.valid p).psh).mp (P.valid p)
    exact ⟨A.identity,P,hd,rfl,global_eq.mpr fun x ↦ SameAt.refl A x (P.function x)⟩

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
