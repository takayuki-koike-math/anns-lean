module

public import ANNSUedaBridge.CenterCartanSerre
public import ANNSUedaBridge.CenterCountable
public import ANNSUedaBridge.KernelLinear

/-! # ANNS IV.6.13. Finite H¹ on the center, with the specified constant scalars. -/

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


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Grauert Oka.Stein Oka.Grauert.Serre
open ANNS.ChapterIV.GermCohomology Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

abbrev structureModule (C : Set X) := SheafOfModules.unit (functions C).R

def reducedIso (C : Set X) : (jets C 0).sheaf ≅ under (structureModule C) :=
  Iso.refl _

variable (a : Oka.Grauert.Atlas (functions C))

theorem scalar_eq (z : ℂ) :
    (a.scalars z : S (⊤ : Opens C) 0) = Line.GlobalJet.const C 0 z :=
  (functions C).ext (fun p => a.ev_scalars z p)

theorem act_reduced (z : ℂ) :
    (jetAction C 0).act z ≫ (reducedIso C).hom =
      (reducedIso C).hom ≫ mult (structureModule C) (a.scalars z) := by
  have e := scalar_eq a z
  change _ = _ ≫ mult (structureModule C) (show S (⊤ : Opens C) 0 from a.scalars z)
  rw [e]
  ext U s
  rfl

theorem finite_reduced [T2Space X] (A : Cover C J Ω) (hc : IsCompact C) :
    FiniteDimensional ℂ (jets C 0).HOne := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := second_countable hc
  let a := atlas A hc
  exact Coeff.Scalar.finiteH a (structureModule C) a.coherent (jetAction C 0)
    (reducedIso C) (act_reduced a)

end Center

end
end ANNS.ChapterIV.SmoothCurve
