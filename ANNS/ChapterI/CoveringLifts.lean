module

public import ANNS.ChapterI.TwoSheetedCovering
public import Mathlib.Topology.Homotopy.Lifting

/-! # ANNS I.7.4: covering-space lifting and fundamental groups

The range criterion is stated with mathlib's fundamental groups; reversing
the multiplication on both groups gives the identical criterion for `Pi1`.
The hypotheses below are weaker than the connected-base hypotheses of ANNS.
-/

@[expose] public section
noncomputable section
open Set Function CategoryTheory

namespace ANNS.AlgebraicTopology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The elementary necessary range inclusion for a composite of continuous maps. -/
theorem range_induced_comp_le (p : C(Z, X)) (F : C(Y, Z)) (y : Y) :
    (FundamentalGroup.map (p.comp F) y).range ≤ (FundamentalGroup.map p (F y)).range := by
  rintro w ⟨a, rfl⟩
  refine ⟨FundamentalGroup.map F y a, ?_⟩
  apply End.ext
  exact Path.Homotopic.Quotient.map_comp.symm

/-- I.7.4: existence and uniqueness of a normalized lift from the subgroup condition. -/
theorem unique_lift_of_range_le [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (p : C(Z, X)) (hp : IsCoveringMap p) (f : C(Y, X)) (y : Y) (z : Z)
    (he : p z = f y)
    (hle : (FundamentalGroup.map f y).range ≤ (FundamentalGroup.mapOfEq p he).range) :
    ∃! F : C(Y, Z), F y = z ∧ p ∘ F = f :=
  hp.existsUnique_continuousMap_lifts_of_range_le he hle

/-- Necessity of the same subgroup condition for every actual lift. -/
theorem range_le_of_lift (p : C(Z, X)) (f : C(Y, X)) (y : Y) (z : Z)
    (he : p z = f y) (F : C(Y, Z)) (h0 : F y = z) (hf : p ∘ F = f) :
    (FundamentalGroup.map f y).range ≤ (FundamentalGroup.mapOfEq p he).range := by
  subst z
  have hcf : p.comp F = f := by ext a; exact congrFun hf a
  subst f
  have hm : FundamentalGroup.mapOfEq p he = FundamentalGroup.map p (F y) := by
    apply MonoidHom.ext
    intro a
    rw [FundamentalGroup.mapOfEq_apply]
    apply End.ext
    simp
  rw [hm]
  exact range_induced_comp_le p F y

/-- The full equivalence in I.7.4, including uniqueness of the lift. -/
theorem lifting_criterion [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (p : C(Z, X)) (hp : IsCoveringMap p) (f : C(Y, X)) (y : Y) (z : Z)
    (he : p z = f y) :
    (∃! F : C(Y, Z), F y = z ∧ p ∘ F = f) ↔
      (FundamentalGroup.map f y).range ≤ (FundamentalGroup.mapOfEq p he).range := by
  constructor
  · rintro ⟨F, ⟨h0, hf⟩, _⟩
    exact range_le_of_lift p f y z he F h0 hf
  · exact unique_lift_of_range_le p hp f y z he

/-- The injectivity of the induced fundamental-group map recalled after I.7.5. -/
theorem covering_induced_injective (p : C(Z, X)) (hp : IsCoveringMap p) (z : Z) :
    Injective (induced p z) := by
  intro a b hab
  apply MulOpposite.unop_injective
  apply End.ext
  apply hp.injective_path_homotopic_map z z
  exact congrArg (fun t : Pi1 X (p z) ↦ t.unop.asHom) hab

end ANNS.AlgebraicTopology
