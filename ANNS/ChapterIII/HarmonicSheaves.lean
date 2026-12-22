module

public import ANNS.ChapterIII.GermwiseSubmodule

/-! # ANNS III.2.78. The four sheaves in (170), with ordinary pointwise complex scalars. -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

open GermCondition

def constants (X : TopCat.{0}) : LinearLocal X ℂ where
  toAddLocal := locallyConstant X ℂ
  smul_mem c h := IsLocallyConstant.comp h (c * ·)

theorem anti_smul {c : ℂ} (h : A.AntiholomorphicAt f x) :
    A.AntiholomorphicAt (c • f) x := by
  have hh : A.Good (fun z ↦ conj c * conj (f z)) x :=
    AnalyticAt.mul analyticAt_const h
  exact hh.congr (Filter.Eventually.of_forall fun z ↦ (map_mul (starRingEnd ℂ) c (f z)).symm)

theorem anti_add (h : A.AntiholomorphicAt f x) (k : A.AntiholomorphicAt g x) :
    A.AntiholomorphicAt (f+g) x := by
  have hh : A.Good (fun z ↦ conj (f z) + conj (g z)) x := AnalyticAt.add h k
  exact hh.congr (Filter.Eventually.of_forall fun z ↦ (map_add (starRingEnd ℂ) (f z) (g z)).symm)

def hol (A : Atlas X) : GermCondition X ℂ where
  holds := A.Good
  congr := Good.congr
  zero _ := analyticAt_const
  add h k := AnalyticAt.add h k
  smul _ h := AnalyticAt.mul analyticAt_const h

def anti (A : Atlas X) : GermCondition X ℂ where
  holds := A.AntiholomorphicAt
  congr h e := Good.congr h (e.mono fun _ he ↦ congrArg (starRingEnd ℂ) he)
  zero x := (show A.Good (fun _ ↦ conj (0:ℂ)) x from analyticAt_const)
  add := anti_add
  smul _ := anti_smul

def pairs (A : Atlas X) : GermCondition X (ℂ × ℂ) where
  holds f x := A.Good (Prod.fst ∘ f) x ∧ A.AntiholomorphicAt (Prod.snd ∘ f) x
  congr h e := ⟨(hol A).congr h.1 (e.mono fun _ he ↦ congrArg Prod.fst he),
    (anti A).congr h.2 (e.mono fun _ he ↦ congrArg Prod.snd he)⟩
  zero x := ⟨(hol A).zero x,(anti A).zero x⟩
  add h k := ⟨(hol A).add h.1 k.1,(anti A).add h.2 k.2⟩
  smul c h := ⟨(hol A).smul c h.1,(anti A).smul c h.2⟩

def pluriharmonic (A : Atlas X) : GermCondition X ℂ where
  holds := A.PluriharmonicAt
  congr := PluriharmonicAt.congr
  zero x := Good.pluri (show A.Good (0 : X → ℂ) x from analyticAt_const)
  add := PluriharmonicAt.add
  smul := PluriharmonicAt.smul

theorem hol_eq (A : Atlas X) (U : Opens X) (f : U → ℂ) :
    (hol A).isSection f ↔ f ∈ A.Ring U := by
  rw [mem_iff]
  constructor
  · exact fun h ↦ ⟨_,h,extZero_eq f⟩
  rintro ⟨g,hg,he⟩
  exact ((hol A).section_iff he).mpr hg

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
