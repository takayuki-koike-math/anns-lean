module

public import Oka.RelativeFlatnessSlice

/-! Comparing the algebraic obstruction on the closed fibre with the geometric fibre dimension of the nonfree locus. -/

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

theorem ring_cut {R : Type} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊔ J)) =
      ringKrullDim ((R ⧸ J) ⧸ I.map (algebraMap R (R ⧸ J))) := by
  let u := Ideal.Quotient.mk J
  have e : (I.map u).comap u = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective' u Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  obtain ⟨v⟩ := FibreDimension.quotient_onto u Ideal.Quotient.mk_surjective (I.map u)
  rw [← e]
  exact ringKrullDim_eq_of_ringEquiv v

theorem obstruction_dim (H : IsStein X.A) (m : Coherent X.R M) (f : X ⟶ Y) (x : X) :
    localDim X.A (nonfree M ∩ fibreSet f x) x =
      Depth.obstruction (X.LocalRing x) (SliceRing f x) (G X.scalars M x) := by
  rw [fibre_obstruction H m f x,StalkRing.maximal_eq Y.T Y.atlas]
  exact ring_cut (obstructionIdeal M x) (fibreCut f x)

theorem obstacle_iff (H : IsStein X.A) (m : Coherent X.R M) (f : X ⟶ Y) (x : X) (d : ℕ) :
    x ∈ onSet f (nonfree M) d ↔
      d ≤ Depth.obstruction (X.LocalRing x) (SliceRing f x) (G X.scalars M x) := by
  rw [onSet,Set.mem_ofPred_eq,obstruction_dim H m]
  refine ⟨And.right,fun h => ⟨(nonfree_iff m x).mpr ?_,h⟩⟩
  intro t
  rw [Depth.free_obstruction,← WithBot.coe_natCast] at h
  exact (WithBot.bot_lt_coe _).not_ge h
end Oka.Grauert.AnalyticSpace.RelativeFlatness
