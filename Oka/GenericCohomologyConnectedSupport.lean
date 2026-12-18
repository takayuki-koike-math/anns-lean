module

public import Oka.GenericCohomologyConnected
public import Oka.LeraySectionSupport

/-! Support, vanishing and a uniform cohomology bound after any further change of connected good base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange AnalyticFiltration Constructible
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt
variable {ι α : Type} [Finite ι] {H : Y → α} {L : ι → SheafOfModules.{0} X.R}

variable (h : ProperSupport f.base M) (m : Coherent X.R M) (t : ∀ z, OnBase f M i z)
include h m t

theorem OnBase.off (s : IsPullback j g f i) (q : ℕ) (z : Z) :
    z ∉ moduleSupport ((image g q).obj ((pull j).obj M)) ↔
      dimension f M q (i.base z) = 0 := by
  have p := proper_module s h
  have c := coherent_pull j m
  rw [← TopDegree.dimension_pull h s q z,rank p c (OnBase.square h m t s z)]
  exact (LocalRank.size_zero Z.T Z.scalars _ z Z.atlas (RingHom.ext Z.reduce_constant)
    (AnalyticSpace.on_support g p c q).1).symm

theorem OnBase.vanish_iff (s : IsPullback j g f i) (q : ℕ) :
    IsZero ((image g q).obj ((pull j).obj M)) ↔ ∀ z : Z, dimension f M q (i.base z) = 0 := by
  rw [Leray.zero_support]
  exact ⟨fun u z => (OnBase.off h m t s q z).mp (by rw [u]; exact notMem_empty _),
    fun u => eq_empty_of_forall_notMem fun z => (OnBase.off h m t s q z).mpr (u z)⟩

theorem OnBase.connected_vanish [PreconnectedSpace Z] (s : IsPullback j g f i)
    (q : ℕ) (z : Z) :
    IsZero ((image g q).obj ((pull j).obj M)) ↔ dimension f M q (i.base z) = 0 := by
  rw [OnBase.vanish_iff h m t s q]
  exact ⟨fun k => k z,fun k y => (congrFun (OnBase.constant h m t y z) q).trans k⟩

theorem OnBase.bound [ConnectedSpace Z] :
    ∃ d, ∀ q ≥ d, ∀ {T D : AnalyticSpace} (k : D ⟶ Z) {a : T ⟶ X} {b : T ⟶ D},
      IsPullback a b f (k ≫ i) → IsZero ((image b q).obj ((pull a).obj M)) := by
  obtain ⟨_,_,r,d,u,e,_⟩ := on_connected h m t (FibreProduct.canonical f i)
  refine ⟨d,fun q l _ _ k _ _ s => ?_⟩
  apply (OnBase.vanish_iff h m (OnBase.restrict h m k (fun _ => t _)) s q).mpr
  exact fun z => (congrFun (e (k.base z)) q).trans (u q l)
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
