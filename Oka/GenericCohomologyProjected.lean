module

public import Oka.GenericCohomologyFamilies
public import Oka.AnalyticSpaceSupportPull
public import Oka.HigherSupport
public import Oka.TopDegreeFibreDimensions

/-! Projected supports bound all cohomology numbers and the entire exceptional locus, and behave well under base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange AnalyticFiltration Constructible FibreDimension
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt
variable {ι α : Type} {H : Y → α} {L : ι → SheafOfModules.{0} X.R}

def projected (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) : Set Y :=
  f.base '' moduleSupport M

theorem projected_pull_subset (s : IsPullback j g f i) (m : Coherent X.R M) :
    projected g ((pull j).obj M) ⊆ i.base ⁻¹' projected f M := by
  rintro _ ⟨w,t,rfl⟩
  rw [support_pull j m.1] at t
  exact ⟨j.base w,t,congrArg (fun u : W ⟶ Y => u.base w) s.w⟩

theorem projected_pull (s : IsPullback j g f i) (m : Coherent X.R M) :
    projected g ((pull j).obj M) = i.base ⁻¹' projected f M := by
  refine Subset.antisymm (projected_pull_subset s m) ?_
  rintro z ⟨x,v,e⟩
  obtain ⟨w,k,l⟩ := BaseChange.pair s x z e
  exact ⟨w,by rw [support_pull j m.1,Set.mem_preimage,k]; exact v,l⟩

theorem locally_finite_pull (s : IsPullback j g f i) (m : ∀ j, Coherent X.R (L j))
    (u : LocallyFinite (fun t => projected f (L t))) :
    LocallyFinite (fun t => projected g ((pull j).obj (L t))) :=
  (u.preimage_continuous i.base.hom.continuous).subset fun t => projected_pull_subset s (m t)

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem exceptional_subset : exceptional f M ⊆ projected f M := by
  intro y t
  by_contra e
  refine (outside f M y).mpr ?_ t
  refine ⟨fun x a => flat_off f (fun u => e ⟨x,u,a⟩),fun q => ?_⟩
  have k := on_support f h m q
  have z : y ∉ moduleSupport ((image f q).obj M) :=
    fun b => e ((higher_support f.lift X.atlas Y.atlas h m q).2.1 b)
  have := Principal.off_stalk Y.scalars y z
  apply (LocalRank.free_iff Y.T Y.scalars _ y k).mp
  exact (inferInstance : Module.Free (Y.LocalRing y) (G Y.scalars ((image f q).obj M) y))

theorem zero_off (t : y ∉ projected f M) (q : ℕ) :
    dimension f M q y = 0 := by
  apply TopDegree.zero_off_jump h m
  rw [projected,← jumpOn_zero] at t
  exact fun a => t (TopDegree.jumpOn_mono f _ (Nat.zero_le q) a)
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
