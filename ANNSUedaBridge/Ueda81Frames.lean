module

public import ANNSUedaBridge.Ueda81Specified

/-! # ANNS IV.8.1. Unitary frame data and arbitrary sections of the quotient sheaf. -/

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

/-- The chosen locally constant Tᵢⱼ give the transition rule
φ(eᵢ) = Tᵢⱼ φ(eⱼ). The first image is a frame of the conormal module
I / I², specified in the quotient rings. No choice of defining functions
on the ambient patches is included. -/
structure FlatData (C : Set X) (J : Type) where
  V : J → Set X
  cover : C ⊆ ⋃ i,V i
  line : Line V
  locally_constant : ∀ i j,
    IsLocallyConstant (fun x : ↥(V i ∩ V j) => line.g i j x)
  unit_norm : ∀ i j x, x ∈ V i ∩ V j → ‖line.g i j x‖ = 1
  first : line.JetSection C 1
  vanishes : ∀ i (p : C) (hi : p ∈ line.patches C i),
    pointTruncate (E := ℂ × ℂ) C (Nat.zero_le 1) p ((first.part i).val ⟨p,hi⟩) = 0
  spans : ∀ i (p : C) (hi : p ∈ line.patches C i) (g : Stalk p.val),
    g ∈ ideal C p.val → ∃ a : Stalk p.val,
      Ideal.Quotient.mk (ideal C p.val ^ 2) g =
        Ideal.Quotient.mk _ a * (first.part i).val ⟨p,hi⟩

namespace FlatData

/-- In a rank-one frame a linear map is uniquely determined by the
image of the frame. The cut condition fixes the entire identification. -/
def DefiningJet (D : FlatData C J) (n : ℕ) :=
  {s : D.line.JetSection C (n+1) // s.cut (Nat.succ_pos n) = D.first}

variable {D : FlatData C J}

namespace DefiningJet

def image (s : D.DefiningJet n) : D.line.JetSection C (n+1) := s.val

theorem first_eq (s : D.DefiningJet n) : s.image.cut (Nat.succ_pos n) = D.first :=
  s.property

def cut (s : D.DefiningJet (n+1)) : D.DefiningJet n :=
  ⟨s.image.cut (Nat.le_succ (n+1)),by rw [Line.JetSection.cut_comp]; exact s.first_eq⟩

/-- Lifting means literal equality to the specified quotient-sheaf section. -/
def Lifts (s : D.DefiningJet n) : Prop :=
  ∃ t : D.DefiningJet (n+1), t.cut = s

theorem ext {s t : D.DefiningJet n} (he : ∀ i (p : C) (hi : p ∈ D.line.patches C i),
    (s.image.part i).val ⟨p,hi⟩ = (t.image.part i).val ⟨p,hi⟩) : s = t := by
  apply Subtype.ext
  apply Line.JetSection.ext
  intro i
  apply Subtype.ext
  funext p
  exact he i p.val p.property

theorem vanishes (s : D.DefiningJet n) (i : J) (p : C) (hi : p ∈ D.line.patches C i) :
    pointTruncate (E := ℂ × ℂ) C (Nat.zero_le (n+1)) p ((s.image.part i).val ⟨p,hi⟩) = 0 := by
  have e : s.image.cut (Nat.zero_le (n+1)) = D.first.cut (Nat.zero_le 1) := by
    rw [← s.first_eq,Line.JetSection.cut_comp]
  exact (congrArg (fun u : D.line.JetSection C 0 => (u.part i).val ⟨p,hi⟩) e).trans
    (D.vanishes i p hi)

end DefiningJet

variable [T2Space X]

theorem coefficient (D : FlatData C J) (i j : J) (x : X) (hx : x ∈ D.V i ∩ D.V j) :
    D.line.coefficient i j x hx = scalar x (D.line.g i j x) := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  exact locallyConstant_on_open_eventually_eq _ ((D.line.isOpen i).inter (D.line.isOpen j))
    (D.line.g i j) (D.locally_constant i j) x hx

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
