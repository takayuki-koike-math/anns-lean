module

public import ANNS.ChapterIII.KazamaCompactCharts

/-! # ANNS III.2.199. Compact convergence on global sections gives the degree-zero topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1160000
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

theorem domain_first (U : Opens ℂ) :
    MapsTo (π A hu) (patch U A.l A.M) (domain A hu U) :=
  fun x hx => Or.inl ⟨x,hx,rfl⟩

theorem domain_second (U : Opens ℂ) :
    MapsTo (π A hu) (patch U A.m A.top) (domain A hu U) :=
  fun x hx => Or.inr ⟨x,hx,rfl⟩

theorem read_cycles (s : O A hu (domain A hu U)) :
    (cycles A hu c s).val =
      (readPatch A hu _ A.pos (domain_first A hu U) s,
       readPatch A hu _ A.mpos (domain_second A hu U) s) := by
  let f := pairMap A hu U s
  change pieces A hu U f = _
  apply Prod.ext
  · apply band_ext
    intro x
    exact ((read_eq (pieces A hu U f).1 x).trans (rep_first A hu f x.property)).trans
      (readPatch_apply A hu A.pos (domain_first A hu U) s x).symm
  apply band_ext
  intro x
  exact ((read_eq (pieces A hu U f).2 x).trans (rep_second A hu f x.property)).trans
    (readPatch_apply A hu A.mpos (domain_second A hu U) s x).symm

def cyclesTop :
    let _ := sectionTop A hu (domain A hu U)
    O A hu (domain A hu U) ≃L[ℂ] H0 A (c hu) := by
  let _ := sectionTop A hu (domain A hu U)
  apply byTesting (cycles A hu c)
  intro T _ f
  refine (sections_cont_pair A hu A.pos A.mpos (domain_first A hu U)
    (domain_second A hu U) (fun _ hz => hz) f).trans ?_
  constructor
  · intro h
    apply continuous_induced_rng.mpr
    exact h.congr fun t => (read_cycles A hu c (f t)).symm
  intro h
  exact (continuous_subtypeVal.comp h).congr fun t => read_cycles A hu c (f t)

theorem cyclesTop_apply (s : O A hu (domain A hu U)) :
    let _ := sectionTop A hu (domain A hu U)
    cyclesTop A hu c s = cycles A hu c s := rfl

def sectionsZeroTop :
    let _ := sectionTop A hu (domain A hu U)
    let _ := zeroTopology A hu c
    sheafH A hu U 0 ≃L[ℂ] O A hu (domain A hu U) := by
  let _ := sectionTop A hu (domain A hu U)
  let _ := zeroTopology A hu c
  exact (viaIso (fromSheafZero A hu c).symm).symm.trans (cyclesTop A hu c).symm

theorem sectionsZeroTop_apply (x : sheafH A hu U 0) :
    let _ := sectionTop A hu (domain A hu U)
    let _ := zeroTopology A hu c
    sectionsZeroTop A hu c x = sectionsZero A hu U x :=
  (cycles A hu c).symm_apply_apply (sectionsZero A hu U x)

theorem zero_induced :
    zeroTopology A hu c = TopologicalSpace.induced
      (fun x => asFunction A hu (domain A hu U) (sectionsZero A hu U x)) inferInstance := by
  let _ := sectionTop A hu (domain A hu U)
  let _ := zeroTopology A hu c
  have k := (asFunction_embedding A hu (domain A hu U)).comp
    (sectionsZeroTop A hu c).toHomeomorph.isEmbedding
  have e : asFunction A hu (domain A hu U) ∘ (sectionsZeroTop A hu c).toHomeomorph =
      fun x => asFunction A hu (domain A hu U) (sectionsZero A hu U x) :=
    funext fun x => congrArg (asFunction A hu (domain A hu U)) (sectionsZeroTop_apply A hu c x)
  rw [e] at k
  exact k.isInducing.eq_induced

end ANNS.ChapterIII.Kazama.Suspension
