module

public import ANNS.ChapterIII.GrauertLeray
public import ANNS.ChapterIII.GrauertBallBasis
public import ANNS.ChapterIII.SteinStrongComplete

/-! # ANNS III.2.156. A countable locally finite Leray covering by coordinate balls -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)

open ANNS.ChapterIII.Bumping.Support
open Contraction (sublevel)
open Exhaustion (Exhausts)
open Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
open Exhaustion Contraction Oka.Grauert
variable {ι : Type} {B : ι → Opens R.space}
variable (r : IsComplexManifold R)
open scoped Topology

/-- All coordinate ball coverings are Leray, with no condition on their multiplicity. -/
theorem balls_leray (l : Coherent M) (b : ι → Region (ThickModel.functions h))
    (e : (⨆ i, (b i).dom) = ⊤) : Leray (CoherentCech.sheaf M) (fun i => (b i).dom) :=
  Bumping.leray (X := OkaSpace.analytic h) (M := M) ((coherent_iff_oka M).mp l)
    (fun i => (b i).stein) e

theorem open_stein_iff :
    SteinOpen (ThickModel.functions h) U ↔ SteinSpace (R.restrict U) := by
  refine ⟨fun s => ?_,stein_on_open h⟩
  let Z := OpenPart.space (X := OkaSpace.analytic h) U
  exact (stein_iff_oka (open_complex h U)).mpr (change_functions (X := Z)
    (ThickModel.atlas (open_complex h U)) (Exhaustion.same Z).symm s)

theorem ball_complete (b : Region (ThickModel.functions h)) :
    StronglyOneComplete (open_complex h b.dom) :=
  complete_of_stein _ ((open_stein_iff h).mp b.stein)

/-- The coordinate in the original atlas at the given point. -/
def atlas_coordinate (r : IsComplexManifold R) (x : R.space) :
    Coordinate (ThickModel.functions h) :=
  let B := r.chart.atlas
  let a := B.chart x
  let p := (B.admits_chart x).patch (B.mem x)
  let b := (Potentials.same_manifold r).symm.patch p
  ⟨a.dim,a.e,b.pres⟩

/-- Charts extend over the closures. The cover is chosen before the sheaf. -/
theorem ball_cover :
    ∃ (J : Type) (_ : Countable J) (b : J → Region (ThickModel.functions h)),
      (⨆ i, (b i).dom) = ⊤ ∧
      LocallyFinite (fun i => ((b i).dom : Set R.space)) ∧
      (∀ i, IsCompact (closure ((b i).dom : Set R.space)) ∧
        closure ((b i).dom : Set R.space) ⊆ (b i).a.e.source) ∧
      (∀ i, ∃ x, (b i).a = atlas_coordinate h r x) ∧
      (∀ i, StronglyOneComplete (open_complex h (b i).dom)) ∧
      ∀ M : SheafOfModules.{0} (structureSheaf R), Coherent M →
        Leray (CoherentCech.sheaf M) (fun i => (b i).dom) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let K := CompactExhaustion.choice R.space
  let C := {b : Region (ThickModel.functions h) // ∃ x, b.a = atlas_coordinate h r x}
  let F (b : C) := b.val.dom
  have q (x : R.space) (S : Set R.space) (s : S ∈ 𝓝 x) :
      ∃ i : C, x ∈ F i ∧ (F i : Set R.space) ⊆ S := by
    have p : x ∈ (atlas_coordinate h r x).e.source := r.chart.atlas.mem x
    obtain ⟨b,j,u,v⟩ := Region.around _ p s
    exact ⟨⟨b,x,j⟩,u,b.subset.trans v⟩
  obtain ⟨J,c,b,e,f⟩ := basis_cover K F q
  exact ⟨J,c,fun i => (b i).val,e,f,fun i => (b i).val.closure,
    fun i => (b i).property,fun i => ball_complete h _,fun _ l => balls_leray h l _ e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

