module

public import Oka.GenericCohomologyConnectedSupport

/-! Connected smooth Grauert strata with the frontier condition and prescribed constructible invariants. -/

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

theorem connected_pieces (h : ∀ j, ProperSupport f.base (L j)) (m : ∀ j, Coherent X.R (L j))
    (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y)
      (A : ∀ i : P.Index, Stratum Y (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted H ∧
      ∀ i, (A i).Regular ∧ ConnectedSpace (A i).space ∧
        AnalyticDimension.PureDim (A i).space.A univ (P.pieceDim i) ∧
        ∀ j, ∀ z, OnBase f (L j) (A i).map z := by
  obtain ⟨P,A,b,t,k,w⟩ := (general_family h m).pieces v
  exact ⟨P,A,b,t,fun i => ⟨k i,(A i).connected_space (P.piece_connected i),b.pure (A i),
    fun j => OnBase.restrict (h j) (m j) (OpenPart.inclusion (A i).domain)
      (fun z => w i _ z.property j)⟩⟩

theorem strata (h : ProperSupport f.base M) (m : Coherent X.R M) :
    ∃ (P : AnalyticFiltration Y)
      (A : ∀ i : P.Index, Stratum Y (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted (numbers f M) ∧
      ∀ i, (A i).Regular ∧ ConnectedSpace (A i).space ∧
        AnalyticDimension.PureDim (A i).space.A univ (P.pieceDim i) ∧
        ∀ z, OnBase f M (A i).map z := by
  obtain ⟨P,A,b,t,k⟩ := connected_pieces (L := fun _ : Unit => M)
    (fun _ => h) (fun _ => m) (stratified h m)
  exact ⟨P,A,b,t,fun i => ⟨(k i).1,(k i).2.1,(k i).2.2.1,(k i).2.2.2 ()⟩⟩

theorem common_bound [ConnectedSpace Z] (h : ∀ j, ProperSupport f.base (L j))
    (m : ∀ j, Coherent X.R (L j)) (t : ∀ j, ∀ z, OnBase f (L j) i z) :
    ∃ d, ∀ j, ∀ q ≥ d, ∀ {T D : AnalyticSpace} (k : D ⟶ Z) {a : T ⟶ X} {b : T ⟶ D},
      IsPullback a b f (k ≫ i) → IsZero ((image b q).obj ((pull a).obj (L j))) := by
  choose d w using fun j => OnBase.bound (h j) (m j) (t j)
  obtain ⟨n,u⟩ := (Set.finite_range d).bddAbove
  exact ⟨n,fun j q l => w j q ((u (mem_range_self j)).trans l)⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
