module

public import Oka.AnalyticSpaceSteinCriterion
public import Oka.AnalyticSpaceCohomologyFunctions

/-! For a proper map to the reduced point, being a Stein projection is equivalent to having one independent global function. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {W X Y Z : AnalyticSpace} (g : X ⟶ pt) (h : IsProperMap g.base)

open Cohomology

theorem point_constants : Function.Bijective pt.scalars :=
  ⟨fun a b e => (pt.residue_scalar star a).symm.trans
    ((congrArg (fun t => pt.residue star (StalkRing.global pt.R star t)) e).trans
      (pt.residue_scalar star b)), pt.atlas.scalars_onto⟩

theorem point_iso : IsIso g.lift.σ ↔ Function.Bijective X.scalars := by
  have e : Transfer.pull g.lift.σ ⊤ ∘ pt.scalars = X.scalars := funext g.constants
  rw [← e, Function.Bijective.of_comp_iff _ point_constants,Evaluated.iso_iff]
  refine ⟨fun a => a ⊤,fun a V => ?_⟩
  by_cases t : star ∈ V
  · obtain rfl : V = ⊤ := top_unique fun x _ => Subsingleton.elim star x ▸ t
    exact a
  have l (x : pt) (k : x ∈ V) : False := t (Subsingleton.elim x star ▸ k)
  exact ⟨fun _ _ _ => GermFamily.germ_ext fun x => (l x x.property).elim,
    fun _ => ⟨0,GermFamily.germ_ext fun x => (l (g.base x.val) x.property).elim⟩⟩

def constantLinear (X : AnalyticSpace) : ℂ →ₗ[ℂ] ↥(globalFunctions X) where
  toFun := X.scalars
  map_add' := map_add _
  map_smul' := fun a b => map_mul X.scalars a b

include h
theorem point_iff : SteinProjection g ↔ Function.Bijective X.scalars :=
  ⟨fun a => (point_iso g).mp a.structure_iso,fun a => ⟨h,(point_iso g).mpr a⟩⟩

theorem point_rank : SteinProjection g ↔ Module.finrank ℂ ↥(globalFunctions X) = 1 := by
  rw [point_iff g h]
  let a := constantLinear X
  constructor
  · intro b
    exact (LinearEquiv.ofBijective a b).symm.finrank_eq.trans (Module.finrank_self ℂ)
  intro d
  have e := globalEquiv X (BaseChange.functions X)
  have := Cohomology.finite g _ 0 (properSupport_of_proper h _) X.coherent
  have : FiniteDimensional ℂ ↥(globalFunctions X) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have : Nontrivial (Coeff X.R ⊤) := Module.nontrivial_of_finrank_pos
    (M := ↥(globalFunctions X)) (R := ℂ) (Nat.zero_lt_one.trans_eq d.symm)
  exact ⟨X.scalars.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := a) ((Module.finrank_self ℂ).trans d.symm)).mp X.scalars.injective⟩
end SteinProjection
end Oka.Grauert.AnalyticSpace
