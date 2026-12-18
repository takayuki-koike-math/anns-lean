module

public import Oka.GenericCohomologyRegular
public import Oka.AnalyticFiltrationPieceDimension

/-! A constant cohomology profile of finite support on each connected good base. -/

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

theorem OnBase.constant [PreconnectedSpace Z] (h : ProperSupport f.base M)
    (m : Coherent X.R M) (t : ∀ z, OnBase f M i z) (z v : Z) :
    numbers f M (i.base z) = numbers f M (i.base v) := by
  have e := (on_base h m t (FibreProduct.canonical f i)).2.2.2.2
  have l : IsLocallyConstant (fun x => numbers f M (i.base x)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨U,u,_,_,k⟩ := e x
    filter_upwards [U.isOpen.mem_nhds u] with y w
    exact funext (k y w)
  exact l.apply_eq_of_preconnectedSpace z v

theorem on_connected [ConnectedSpace Z] (h : ProperSupport f.base M)
    (m : Coherent X.R M) (t : ∀ z, OnBase f M i z) (s : IsPullback j g f i) :
    (∀ w, FlatOver g.lift ((pull j).obj M) W.scalars w) ∧
    (∀ q, CommutesUniversally g ((pull j).obj M) q) ∧
      ∃ (r : ℕ → ℕ) (d : ℕ), (∀ q ≥ d, r q = 0) ∧
        (∀ z, numbers f M (i.base z) = r) ∧
        ∀ z : Z, ∃ U : Opens Z, z ∈ U ∧
          ∀ q, ImageRank.TrivialOn ((image g q).obj ((pull j).obj M)) U (r q) := by
  obtain ⟨_,_,l,b,e⟩ := on_base h m t s
  obtain ⟨p⟩ := (inferInstance : Nonempty Z)
  obtain ⟨_,_,⟨d,a⟩,_⟩ := e p
  refine ⟨l,b,numbers f M (i.base p),d,a,fun z => OnBase.constant h m t z p,?_⟩
  intro z
  obtain ⟨U,u,_,k,_⟩ := e z
  rw [← OnBase.constant h m t z p]
  exact ⟨U,u,k⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
