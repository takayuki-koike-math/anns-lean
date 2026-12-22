module

public import ANNSUeda.PreparedType

/-! # ANNS IV.8.13. The actual normal module and the ordinary Picard group. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

abbrev Pic (C : Set X) := OrdinaryGluing.ordinaryPicardTheory C

theorem facts (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : ClassicalCoverFacts X :=
  (surfaceCartanCore_from_anns X).toClassicalAnalyticFoundations.toClassicalLocalFoundations.toClassicalCoverFoundations.toClassicalCoverFacts

def presentation : ManuscriptNormalPresentation C (hs.reduced hc.isClosed)
    (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced
      (Conormal.normalModuleSheaf (E := ℂ × ℂ) C) :=
  manuscriptNormalModel _ _ _ _

/-- Class of the normal line, dual to the conormal module I/I². -/
def normal : Ordinary.PicardClass C :=
  Ordinary.manuscriptNormalClass (presentation hs hc)

def Unitary : Prop := normal hs hc ∈ (Pic C).unitary

def Torsion : Prop :=
  letI := (Pic C).group
  IsOfFinOrder (normal hs hc)

def NormalPower (m : ℕ) : Prop :=
  letI := (Pic C).group
  normal hs hc ^ m = 1

def exponent : ℕ :=
  letI := (Pic C).group
  orderOf (normal hs hc)

theorem torsion_iff :
    Torsion hs hc ↔ ∃ m : ℕ,0 < m ∧ NormalPower hs hc m := by
  let _ := (Pic C).group
  exact isOfFinOrder_iff_pow_eq_one

def Arithmetic (h : Unitary hs hc) (d : Ordinary.EuclideanPicardMetric (Pic C)) : Prop :=
  letI := d.metric
  Ordinary.IsDiophantine (⟨normal hs hc,h⟩ : (Pic C).UnitaryClass)

def FormalType (L : Ordinary.ExtensionOf (Pic C) (normal hs hc)) : Prop :=
  Ueda.Manuscript.InfiniteType C (hs.reduced hc.isClosed)
    (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val

end
end ANNS.ChapterIV.SmoothCurve
