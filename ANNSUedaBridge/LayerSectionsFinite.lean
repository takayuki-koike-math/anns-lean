module

public import ANNSUedaBridge.LayerFirstFinite

/-! # ANNS IV.6.13. The global graded pieces are finite-dimensional without unitary comparison. -/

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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

open Oka.Grauert.Serre
open Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

open Line.GlobalJet

def globalMap (C : Set X) (n : ℕ) : layer C (n+1) →+ H (⊤ : Opens C) n where
  toFun s := ⟨s.val.val,(degree_test _).mpr ⟨s.val.property,fun p =>
    (lower_eq_zero p.val _).mpr (s.property p.val)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem globalMap_injective (C : Set X) (n : ℕ) : Injective (globalMap C n) := by
  intro s t e
  exact Subtype.ext (Subtype.ext (congrArg (fun a : H (⊤ : Opens C) n => a.val) e))

theorem globalMap_smul (a : Oka.Grauert.Atlas (functions C)) (n : ℕ) (z : ℂ)
    (s : layer C (n+1)) :
    globalMap C n (z • s) = (mult (sheaf C n) (a.scalars z)).hom.app (op ⊤) (globalMap C n s) := by
  apply Subtype.ext
  funext q
  exact (ev_smul q.val (n+1) z s.val).trans
    (mult_point a z (globalMap C n s) q).symm

theorem finite_sections [T2Space X] (A : Cover C J Ω)
    (h : interior C = ∅) (hc : IsCompact C) (n : ℕ) :
    FiniteDimensional ℂ (layer C (n+1)) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := second_countable hc
  let a := atlas A hc
  exact Coeff.Scalar.finiteSections a (sheaf C n) (coherent A h hc n)
    (globalMap C n) (globalMap_injective C n) (globalMap_smul a n)

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
