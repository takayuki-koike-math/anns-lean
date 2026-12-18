module

public import Oka.RelativeFlatnessAmbient
public import Oka.NormalizeRegularPatch
public import Oka.AnalyticSpaceReduction

/-! Parameters and dense flat fibres on a reduced coordinate patch. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {r : ℕ} {s : Fin r → Y.A.Global}

theorem open_reduced (c : ∀ x : X, IsReduced (X.LocalRing x)) (U : Opens X)
    (x : OpenPart.space U) : IsReduced ((OpenPart.space U).LocalRing x) := by
  let j := OpenPart.inclusion (X := X) U
  let e := RingEquiv.ofBijective (j.stalkMap x) ((OpenPart.immersion U).stalk x)
  let _ := c (j.base x)
  exact isReduced_of_injective e.symm e.symm.injective

theorem patch_parameters (h : IsReduced (X.LocalRing x)) (c : Coordinate.Patch X.A I) :
    HasParameters (X.LocalRing x) (Fintype.card I) := by
  have a : Function.Bijective (reduce X.T x) := by
    refine ⟨?_,reduce_onto X.T x⟩
    rw [RingHom.injective_iff_ker_eq_bot,reduction_kernel,nilradical_eq_zero]
    rfl
  let e := RingEquiv.ofBijective (reduce X.T x) a
  apply move_parameters (R := X.reduction.LocalRing x) e.symm
  let l := (Coordinate.params c x).map (StalkRing.global X.A.R x)
  have w : Ideal.ofList l = maximal (unthick X.A) x := Coordinate.spans c x
  refine ⟨l,?_,Coordinate.base_regular c x,w.trans
    (StalkRing.maximal_eq (unthick X.A) X.atlas x)⟩
  rw [List.length_map,Coordinate.length]

theorem patch_tuple (c : Coordinate.Patch Y.A (Fin r)) :
    ∃ s : Fin r → Y.A.Global, Y.A.tuple s = c.t := by
  choose s b using fun i : Fin r =>
    c.model.pull ⊤ (fun z => z i) (fun _ _ => Coordinate.analytic_coord i _)
  exact ⟨s,funext fun y => funext fun i => b i ⟨y,trivial⟩⟩

theorem patch_dense (f : X ⟶ Y) (m : Coherent X.R M) (c : Coordinate.Patch Y.A (Fin r))
    (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    Dense (badBase f M)ᶜ := by
  obtain ⟨s,e⟩ := patch_tuple c
  have u := meagre f m s (fun y => by
    simpa only [Fintype.card_fin] using patch_parameters (h y) c)
  rw [e] at u
  have d : Dense (c.t '' badBase f M)ᶜ := dense_of_mem_residual u
  rw [dense_iff_inter_open]
  intro U o k
  obtain ⟨_,⟨y,a,rfl⟩,v⟩ := d.inter_open_nonempty _ (c.opened _ o) (k.image c.t)
  exact ⟨y,a,fun z => v ⟨y,z,rfl⟩⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
