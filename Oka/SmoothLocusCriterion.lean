module

public import Oka.SmoothLocusImmersion

/-! Regular local rings are precisely reduced points admitting a Euclidean analytic chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}

theorem open_iff (h : OpenImmersion f) (x : X) :
    IsRegularLocalRing (X.LocalRing x) ↔ IsRegularLocalRing (Y.LocalRing (f.base x)) :=
  (regular_equiv (RingEquiv.ofBijective (f.stalkMap x) (h.stalk x))).symm

theorem ambient_of_regular (h : IsRegularLocalRing (X.LocalRing x)) :
    IsDomain (X.LocalRing x) ∧ x ∈ reg X.A := by
  obtain ⟨U,u,V,j,c⟩ := minimal_embedding x
  let p : OpenPart.space U := ⟨x,u⟩
  have l := (open_iff (OpenPart.immersion U) p).mpr h
  have b : Function.Bijective (j.stalkMap p) := by
    apply bijective c
    rw [(regular_iff p).mp l,Fintype.card_fin]
    exact (congrArg (Nat.cast : ℕ → WithBot ℕ∞) (OpenPart.dimension U p)).ge
  have r : p ∈ reg (onOpen X.A U) := interior_reg c b
  let e := RingEquiv.ofBijective (j.stalkMap p) b
  let d := RingEquiv.ofBijective ((OpenPart.inclusion U).stalkMap p)
    ((OpenPart.immersion U).stalk p)
  let _ := patch_domain (j.base p)
  exact ⟨(d.trans e.symm).injective.isDomain (d.trans e.symm),reg_of_open r⟩

theorem criterion (x : X) :
    IsRegularLocalRing (X.LocalRing x) ↔ IsReduced (X.LocalRing x) ∧ x ∈ reg X.A := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := ambient_of_regular h
    exact ⟨inferInstance,b⟩
  exact fun h => regular_of_reg h.1 h.2

theorem strict_iff (x : X) :
    localDim X.A univ x < embeddingDimension x ↔ ¬IsRegularLocalRing (X.LocalRing x) := by
  rw [regular_iff,lt_iff_le_and_ne,and_iff_right (bound x)]

theorem parameters_iff (x : X) :
    IsRegularLocalRing (X.LocalRing x) ↔
      Depth.HasParameters (X.LocalRing x) (embeddingDimension x) := by
  refine ⟨fun h => ?_,regular_of_parameters⟩
  obtain ⟨n,g⟩ := parameters_of_reg ((criterion x).mp h).1 ((criterion x).mp h).2
  have e : n = embeddingDimension x :=
    Nat.cast_injective (R := WithBot ℕ∞)
      (g.dimension.symm.trans ((dimension x).symm.trans ((regular_iff x).mp h)))
  exact e ▸ g
end Oka.Grauert.AnalyticSpace.SmoothLocus
