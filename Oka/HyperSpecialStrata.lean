module

public import Oka.HyperSpecialOnePoint

/-! Stratification controlling the canonical change from the original base, jointly with every later comparison, on every cohomology sheaf of a bounded-below complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 133000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))

variable {α : Type} {H : Y → α}

include p l in
theorem special_strata_below (m : ℤ) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ r : P.Index, Stratum Y (P.level r.1) (P.piece r)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ r, (A r).Regular ∧ ConnectedSpace (A r).space ∧
          AnalyticDimension.PureDim (A r).space.A univ (P.pieceDim r) ∧
          ∀ n < m, SpecialDegree f K (A r).map n := by
  obtain ⟨P,A,e,b,w⟩ := complex_pieces (prefix_terms p l m) (v.pair (special_below p l m))
  refine ⟨P,A,e,fun i y a => (b i y a).mono fun _ g h => congrArg Prod.fst (g h),fun r => ?_⟩
  obtain ⟨h,c,d,u⟩ := w r
  refine ⟨h,c,d,fun n hn => ⟨(A r).reduced_space,universal_below p l u.groups hn,?_⟩⟩
  intro z x
  exact congrFun (congrArg Prod.snd (b.constant r
    ((A r).range_map.le (mem_range_self z)) ((A r).range_map.le (mem_range_self x)))) ⟨n,hn⟩

include t in
theorem special_strata (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ r : P.Index, Stratum Y (P.level r.1) (P.piece r)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ r, (A r).Regular ∧ ConnectedSpace (A r).space ∧
          AnalyticDimension.PureDim (A r).space.A univ (P.pieceDim r) ∧
          Row.Adapted f K.obj (A r).map ∧ ∀ n, SpecialDegree f K (A r).map n := by
  obtain ⟨P,A,e,b,w⟩ := complex_pieces t (v.pair (special_profiles t))
  refine ⟨P,A,e,fun i y a => (b i y a).mono fun _ g h => congrArg Prod.fst (g h),fun r => ?_⟩
  obtain ⟨h,c,d,u⟩ := w r
  refine ⟨h,c,d,u.rows,fun n => ⟨(A r).reduced_space,ComplexOn.universal t u.groups n,?_⟩⟩
  intro z x
  exact congrFun (congrArg Prod.snd (b.constant r
    ((A r).range_map.le (mem_range_self z)) ((A r).range_map.le (mem_range_self x)))) n
end Oka.Grauert.AnalyticSpace.Cohomology
