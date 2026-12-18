module

public import Oka.AnalyticSpaceFiniteSurjection

/-! Closed immersion criterion via the underlying closed embedding and generation of maximal ideals by pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence ComplexStalk StalkModule
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]

open IsLocalRing

def UnramifiedAt (f : X ⟶ Y) (x : X) : Prop :=
  maximalIdeal (X.LocalRing x) ≤
    Ideal.map (f.stalkMap x) (maximalIdeal (Y.LocalRing (f.base x)))

theorem ClosedImmersion.unramified {f : X ⟶ Y} (h : ClosedImmersion f) (x : X) :
    UnramifiedAt f x := by
  intro u hu
  obtain ⟨v,rfl⟩ := h.onto x u
  exact Ideal.mem_map_of_mem _ ((maximal_iff (f.base x) v).mpr
    ((f.residue x v).symm.trans ((maximal_iff x _).mp hu)))

theorem closed_immersion_iff (f : X ⟶ Y) :
    ClosedImmersion f ↔ Topology.IsClosedEmbedding f.base ∧ ∀ x, UnramifiedAt f x := by
  refine ⟨fun h => ⟨h.closed,h.unramified⟩,fun ⟨h,k⟩ => ⟨h,fun x => ?_⟩⟩
  exact onto_of_maximal f h.isProperMap
    (UnitMap.finite_of_injective f h.isProperMap h.injective) x (k x)

omit [Fintype I] in
theorem unramified_of_functions (f : X ⟶ Y) (x : X) (r : I → Y.LocalRing (f.base x))
    (h : maximalIdeal (X.LocalRing x) = Ideal.span (Set.range fun i =>
      f.stalkMap x (r i) - X.scalarAt x (X.residue x (f.stalkMap x (r i))))) :
    UnramifiedAt f x := by
  unfold UnramifiedAt
  rw [h]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let z := X.residue x (f.stalkMap x (r i))
  have u : r i - Y.scalarAt _ z ∈ maximalIdeal (Y.LocalRing (f.base x)) := by
    apply (maximal_iff _ _).mpr
    rw [map_sub,Y.residue_scalar]
    exact sub_eq_zero.mpr (f.residue x _).symm
  have a := Ideal.mem_map_of_mem (f.stalkMap x) u
  rw [map_sub,show f.stalkMap x (Y.scalarAt _ z) = X.scalarAt x z from f.scalar x _] at a
  exact a
end Oka.Grauert.AnalyticSpace
