module

public import ANNSUeda.ChapterV.RadiusExistence
public import ANNS.ChapterI.SubmeanL1
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # ANNS V.4.6. Intrinsic disc tests and the two Levi signs on a complex surface. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

open scoped Laplacian

/-- Holomorphic disc tests, using exactly the subharmonicity of Chapter I.
This includes functions which are minus infinity on some components. -/
structure PshOn (U : Set X) (f : X → WithBot ℝ) : Prop where
  upper : UpperSemicontinuousOn f U
  disc : ∀ (D : Set ℂ),IsOpen D → ∀ g : ℂ → X,
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ g D → MapsTo g D U →
    ANNS.OneVariable.SubharmonicOn (f ∘ g) D

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem PshOn.mono {U V : Set X} {f : X → WithBot ℝ} (h : PshOn U f) (hs : V ⊆ U) :
    PshOn V f :=
  ⟨h.upper.mono hs,fun D ho g hg hmap => h.disc D ho g hg (hmap.mono_right hs)⟩

abbrev Psh (U : Set X) (u : X → ℝ) := PshOn U (fun x => (u x : WithBot ℝ))

def PshGerm (Z : Set X) (u : X → ℝ) : Prop :=
  ∃ U : Set X,IsOpen U ∧ Z ⊆ U ∧ Psh (U \ Z) u

def line (x : X) (v : ℂ × ℂ) (z : ℂ) : X :=
  (chartAt (ℂ × ℂ) x).symm ((chartAt (ℂ × ℂ) x) x + z • v)

/-- The Levi form evaluated in chart direction v. -/
def levi (u : X → ℝ) (x : X) (v : ℂ × ℂ) : ℝ := Δ (u ∘ line x v) 0 / 4

def Strong (U : Set X) (u : X → ℝ) : Prop :=
  SmoothOn u U ∧ ∀ x ∈ U,∀ v : ℂ × ℂ,v ≠ 0 → 0 < levi u x v

def Negative (U : Set X) (u : X → ℝ) : Prop :=
  SmoothOn u U ∧ ∀ x ∈ U,∃ v : ℂ × ℂ,levi u x v < 0

def StrongEnd (Z : Set X) (a : ℝ) : Prop :=
  ∃ (U : Set X) (φ : X → ℝ),IsOpen U ∧ Z ⊆ U ∧ Strong (U \ Z) φ ∧ Transverse Z a φ

def NegativeEnd (Z : Set X) (a : ℝ) : Prop :=
  ∃ (U : Set X) (ψ : X → ℝ),IsOpen U ∧ Z ⊆ U ∧ Negative (U \ Z) ψ ∧ Transverse Z a ψ

/-- Special output for exponent 2m in the suspension application. The
normal coordinate is allowed to be chosen at each point. The coefficient
extends smoothly and equals one *along the whole curve* on this patch. -/
def NormalizedAt (Z : Set X) (m : ℕ) (φ : X → ℝ) : Prop :=
  ∀ p : Z,∃ (D : Equation Z p) (b : X → ℝ),∀ᶠ x in 𝓝 p.val,
    SmoothAt b x ∧ 0 < b x ∧ (x ∈ Z → b x = 1) ∧
    (x ∉ Z → φ x = ‖D.func x‖ ^ (-(2 * (m : ℝ))) * b x)

end
end ANNS.ChapterV
