module

public import ANNS.ChapterIII.KazamaSectionTopology

/-! # ANNS III.2.199. Detecting compact convergence by restriction to a pair of bands -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 794000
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

variable {T : Type} [TopologicalSpace T]

theorem sections_cont_iff (p : 0 < r) (q : 0 < s)
    (m : MapsTo (π A hu) (patch U r R) W) (n : MapsTo (π A hu) (patch U s t) W)
    (cover : ∀ z ∈ W, z ∈ π A hu '' patch U r R ∨ z ∈ π A hu '' patch U s t)
    (f : T → O A hu W) :
    let _ := sectionTop A hu W
    Continuous f ↔ Continuous (fun x => readPatch A hu W p m (f x)) ∧
      Continuous (fun x => readPatch A hu W q n (f x)) := by
  let _ := sectionTop A hu W
  let _ := (patch_open U r R).locallyCompactSpace
  let _ := (patch_open U s t).locallyCompactSpace
  constructor
  · exact fun h => ⟨(readPatch_cont A hu p m).comp h,(readPatch_cont A hu q n).comp h⟩
  rintro ⟨h,k⟩
  apply continuous_induced_rng.mpr
  refine compact_open_two (onPatch A hu p m) (onPatch A hu q n)
    (onPatch_open A hu p m) (onPatch_open A hu q n) ?_ ?_ ?_
  · rintro ⟨z,hz⟩
    rcases cover z hz with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
    exact Or.inr ⟨⟨x,hx⟩,rfl⟩
  · exact (readBand.continuous.comp h).congr (fun x => viaPatch A hu p m (f x))
  exact (readBand.continuous.comp k).congr (fun x => viaPatch A hu q n (f x))

theorem sections_cont_pair (p : 0 < r) (q : 0 < s)
    (m : MapsTo (π A hu) (patch U r R) W) (n : MapsTo (π A hu) (patch U s t) W)
    (cover : ∀ z ∈ W, z ∈ π A hu '' patch U r R ∨ z ∈ π A hu '' patch U s t)
    (f : T → O A hu W) :
    let _ := sectionTop A hu W
    Continuous f ↔ Continuous (fun x =>
      (readPatch A hu W p m (f x),readPatch A hu W q n (f x))) := by
  let _ := sectionTop A hu W
  refine (sections_cont_iff A hu p q m n cover f).trans ?_
  exact ⟨fun h => h.1.prodMk h.2,fun h => ⟨h.fst,h.snd⟩⟩

theorem sections_cont_single (p : 0 < r) (j : R ≤ ‖a‖*r)
    (f : T → O A hu (region A hu (cell U p j))) :
    let _ := sectionTop A hu (region A hu (cell U p j))
    Continuous f ↔ Continuous (fun x => readCell A hu U p j (f x)) := by
  let _ := sectionTop A hu (region A hu (cell U p j))
  have m : MapsTo (π A hu) (patch U r R) (region A hu (cell U p j)) :=
    fun _ hx => in_region A hu _ hx
  have e := sections_cont_iff A hu p p m m (fun _ hz => Or.inl hz) f
  exact ⟨fun h => (e.mp h).1,fun h => e.mpr ⟨h,h⟩⟩

end ANNS.ChapterIII.Kazama.Suspension

