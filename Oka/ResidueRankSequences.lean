module

public import Oka.ResidueRankCokernel
public import Oka.ComponentsRanks
public import Oka.ConstructibleCriterion

/-! Constructibility for sequences of residue ranks and for the cokernels of a family of sheaf morphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

theorem size_le_of_epi (v : P ⟶ Q) [Epi v] (m : P.IsFiniteType) (y : Y) :
    LocalRank.size Y.T Y.scalars Q y ≤ LocalRank.size Y.T Y.scalars P y := by
  let i := pointIn y
  let e := residueEquiv i star P
  let t := residueEquiv i star Q
  let _ := LocalRank.finite Y.T Y.scalars P (i.base star) Y.atlas (RingHom.ext (reduce_constant Y)) m
  let _ := e.finiteDimensional
  exact t.finrank_eq.le.trans ((LinearMap.finrank_le_finrank_of_surjective
    (ComplexStalk.onto pt.scalars star ((pull i).map v))).trans e.finrank_eq.ge)

theorem corank_le (v : P ⟶ Q) (m : Q.IsFiniteType) (y : Y) :
    corank v y ≤ LocalRank.size Y.T Y.scalars Q y :=
  size_le_of_epi (cokernel.π v) m y

theorem of_conditions {v : ℕ → Y → ℕ} (a : Components.RankConditions Y.A v) :
    Stratified Y (fun y q => v q y) := by
  apply Constructible.of_generic
  intro E t r
  obtain ⟨Z,b,l,w,e⟩ := Components.generic _ a Y.atlas t r
  have j : ¬ E ⊆ Z := by
    intro h
    rw [sdiff_eq_empty.mpr h,closure_empty] at w
    exact r.1.ne_empty w.symm
  exact ⟨Components.least v E,Z,b,⟨l,j⟩,fun y h => funext ((e y h.1).mp h.2)⟩

def sizes (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (q : ℕ) :=
  LocalRank.size Y.T Y.scalars ((image f q).obj M) y

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem size_conditions :
    Components.RankConditions Y.A (fun q y => sizes f M y q) :=
  Components.rank_conditions f.lift M Y.scalars X.atlas Y.atlas h m (RingHom.ext (reduce_constant Y))

theorem sizes_stratified : Stratified Y (sizes f M) :=
  of_conditions (size_conditions h m)

theorem cokernel_conditions {L : ℕ → SheafOfModules.{0} Y.R}
    (v : ∀ q, L q ⟶ (image f q).obj M) (c : ∀ q, (L q).IsFiniteType) :
    Components.RankConditions Y.A (fun q => corank (v q)) where
  analytic i := LocalRank.analytic Y.T Y.scalars _ Y.atlas (RingHom.ext (reduce_constant Y))
    (cokernel_coherent (v i.1) (c _) (on_support f h m i.1)) (i.2+1)
  vanishes p := by
    obtain ⟨n,k⟩ := (size_conditions h m).vanishes p
    refine ⟨n,?_⟩
    filter_upwards [k] with y l q u
    exact Nat.eq_zero_of_le_zero ((corank_le (v q) (on_support f h m q).1 y).trans (l q u).le)
end Oka.Grauert.AnalyticSpace.ResidueRank
