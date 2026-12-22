module

public import ANNS.ChapterIII.KazamaGluing
public import ANNS.ChapterIII.KazamaHZeroSections
public import ANNS.ChapterIII.KazamaQuotientTopology

/-! # ANNS III.2.199. Degree zero of the actual right derived functor and the fixed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

def sectionsZero (U : Opens ℂ) :
    sheafH A hu U 0 ≃ₗ[ℂ] O A hu (domain A hu U) :=
  HZeroSections (X:=base A hu) (ringModule A hu) (domain A hu U)

def fromSheafZero : sheafH A hu U 0 ≃ₗ[ℂ] H0 A (c hu) :=
  (sectionsZero A hu U).trans (cycles A hu c)

abbrev zeroTopology : TopologicalSpace (sheafH A hu U 0) :=
  via (fromSheafZero A hu c).symm

def sheafZero : let _ := zeroTopology A hu c; sheafH A hu U 0 ≃L[ℂ] Fixed (c hu) :=
  let _ := zeroTopology A hu c
  (viaIso (fromSheafZero A hu c).symm).symm.trans (zeroIso A c hu)

theorem sheafZero_apply (s : sheafH A hu U 0) :
    let _ := zeroTopology A hu c
    (sheafZero A hu c s).val = bandMean A.mpos A.second (fromSheafZero A hu c s).val.2 := rfl

theorem zero_rep (s : sheafH A hu U 0) :
    let _ := zeroTopology A hu c
    (fromSheafZero A hu c s).val = diagonal A (sheafZero A hu c s).val :=
  (diagonal_match A c hu (fromSheafZero A hu c s).val (fromSheafZero A hu c s).property).symm

def restriction (h : V ≤ U) (q : ℕ) : sheafH A hu U q →+ sheafH A hu V q :=
  Bump.restriction (complexSpace A hu) (ringModule A hu) (domain_mono A hu h) q

set_option maxRecDepth 5500 in
theorem sectionsZero_res (h : V ≤ U) (s : sheafH A hu U 0) :
    sectionsZero A hu V (restriction A hu h 0 s) =
      rst (ringModule A hu) (domain_mono A hu h) (sectionsZero A hu U s) :=
  zero_restrict (X:=base A hu) (M:=ringModule A hu) (domain_mono A hu h) s

theorem cycles_val (s : sheafH A hu U 0) :
    (fromSheafZero A hu c s).val =
      pieces A hu U (pairMap A hu U (sectionsZero A hu U s)) := rfl

theorem pieces_cut (h : V ≤ U) (s : O A hu (domain A hu U)) :
    pieces A hu V (pairMap A hu V (rst (ringModule A hu) (domain_mono A hu h) s)) =
      cutE0 A h (pieces A hu U (pairMap A hu U s)) := by
  let f := pairMap A hu V (rst (ringModule A hu) (domain_mono A hu h) s)
  let g := pairMap A hu U s
  apply Prod.ext
  · apply band_ext
    intro x
    have e := (read_eq (pieces A hu V f).1 x).trans (rep_first A hu f x.property)
    have t := (read_cutBand h (pieces A hu U g).1 x).trans
      ((read_eq (pieces A hu U g).1 ⟨x.val,x.property.1,h x.property.2⟩).trans
        (rep_first A hu g (x:=x.val) ⟨x.property.1,h x.property.2⟩))
    exact e.trans t.symm
  apply band_ext
  intro x
  have e := (read_eq (pieces A hu V f).2 x).trans (rep_second A hu f x.property)
  have t := (read_cutBand h (pieces A hu U g).2 x).trans
    ((read_eq (pieces A hu U g).2 ⟨x.val,x.property.1,h x.property.2⟩).trans
      (rep_second A hu g (x:=x.val) ⟨x.property.1,h x.property.2⟩))
  exact e.trans t.symm

theorem cycles_cut (d : Circular V) (h : V ≤ U) (s : sheafH A hu U 0) :
    fromSheafZero A hu d (restriction A hu h 0 s) =
      restrictZero A (c hu) (d hu) h (fromSheafZero A hu c s) := by
  apply Subtype.ext
  exact (congrArg (fun t => pieces A hu V (pairMap A hu V t)) (sectionsZero_res A hu h s)).trans
    (pieces_cut A hu h (sectionsZero A hu U s))

theorem sheafZero_natural (d : Circular V) (h : V ≤ U) (s : sheafH A hu U 0) :
    let _ := zeroTopology A hu c
    let _ := zeroTopology A hu d
    sheafZero A hu d (restriction A hu h 0 s) =
      restrictFixed (c hu) (d hu) h (sheafZero A hu c s) := by
  let _ := zeroTopology A hu c
  let _ := zeroTopology A hu d
  exact (congrArg (zeroIso A d hu) (cycles_cut A hu c d h s)).trans
    (zero_natural A c hu d h _)

end ANNS.ChapterIII.Kazama.Suspension

