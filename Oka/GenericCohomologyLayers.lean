module

public import Oka.GenericCohomologyRestriction
public import Oka.GenericCohomologyConstructible
public import Oka.AnalyticFiltrationRealize

/-! On each reduced locally closed stratum there is a flat family with arbitrary base change in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 235000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem general_on_closed : AnalyticFiltration.General Y (fun _ i z => OnBase f M i z) := by
  intro Z i _ r
  let s := FibreProduct.canonical f i
  have p := proper_module s h
  have c := coherent_pull (pullback.fst f i) m
  exact ⟨_,analytic p c,dense p c r,fun _ u => u⟩

theorem on_base (t : ∀ z, OnBase f M i z) (s : IsPullback j g f i) :
    ProperSupport g.base ((pull j).obj M) ∧ Coherent W.R ((pull j).obj M) ∧
      (∀ w, FlatOver g.lift ((pull j).obj M) W.scalars w) ∧
      (∀ q, CommutesUniversally g ((pull j).obj M) q) ∧
      ∀ z, ∃ U : Opens Z, z ∈ U ∧
        (∃ n, ∀ q ≥ n, dimension f M q (i.base z) = 0) ∧
        (∀ q, ImageRank.TrivialOn ((image g q).obj ((pull j).obj M)) U
          (dimension f M q (i.base z))) ∧
        ∀ w ∈ U, ∀ q, dimension f M q (i.base w) = dimension f M q (i.base z) := by
  have v := OnBase.square h m t s
  have p := proper_module s h
  have c := coherent_pull j m
  refine ⟨p,c,fun w => ((outside _ _ _).mp (v _)).1 w rfl,
    fun q _ k => comparison p c k (fun u => v _) q,?_⟩
  intro z
  obtain ⟨U,u,_,⟨d,w⟩,b,l⟩ := window p c (v z)
  have e (z : Z) (q : ℕ) : dimension f M q (i.base z) =
      dimension g ((pull j).obj M) q z := (TopDegree.dimension_pull h s q z).symm
  refine ⟨U,u,⟨d,fun q t => (e z q).trans (w q t)⟩,?_,?_⟩
  · intro q
    rw [e]
    exact b q
  intro a r q
  exact (e a q).trans ((l a r q).trans (e z q).symm)

theorem stratification :
    ∃ (P : AnalyticFiltration Y)
      (A : ∀ n, AnalyticFiltration.Stratum Y (P.level n) (P.layer n)),
      ∀ n, ∀ z, OnBase f M (A n).map z := by
  obtain ⟨P,A,k⟩ := (general_on_closed h m).realize
  exact ⟨P,A,fun n => OnBase.restrict h m (OpenPart.inclusion (A n).domain)
    (fun z => k n _ z.property)⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
