module

public import Oka.ForsterSolveNear

/-! After one shrink of a coordinate domain every section on the larger domain has a bounded holomorphic representative. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace AnalyticSpace.Coordinates SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {V W : Opens (Coordinates.space I)} {U : Opens X}

theorem shrink (V : Opens (Coordinates.space I)) {p : Coordinates.space I} (hp : p ∈ V) :
    ∃ (W : Opens (Coordinates.space I)) (l : W ≤ V), p ∈ W ∧
      ∀ s : Coeff (O I).R V, ∃ b : B W, bounded W b = ρ (O I).R l s := by
  obtain ⟨K,⟨h,k⟩,t⟩ := (compact_basis_nhds p.val).mem_iff.mp
    ((domain V).isOpen.mem_nhds (show p.val ∈ domain V from hp))
  let W := affineOpen (I := I) ⟨interior K,isOpen_interior⟩
  have i : (domain W : Set (I → ℂ)) ⊆ K := interior_subset
  have l : W ≤ V := fun _ m => t (interior_subset m)
  refine ⟨W,l,mem_interior_iff_mem_nhds.mpr h,?_⟩
  intro s
  let a := OpenPart.globalSection V le_rfl s
  have ha := Coordinates.analytic V a
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn (ha.continuousOn.mono t)
  let b : B W := BoundedHolomorphic.ofFun _ (ha.mono (i.trans t)) C (fun y m => hC y (i m))
  refine ⟨b,(O I).ext fun y => ?_⟩
  rw [bounded_loc,← BoundedHolomorphic.function_apply,(O I).res]
  let x : V := ⟨y.val,l y.property⟩
  have e : b.function (loc y) = asFunction V a x.val.val :=
    BoundedHolomorphic.ofFun_apply _ _ _ _ (loc y).property
  rw [e,asFunction_value]
  exact (O I).res (Stein.Open.up_le V)
    ⟨x.val,(Stein.Open.up_mem V x).mpr trivial⟩ s
end Oka.Grauert.Forster
