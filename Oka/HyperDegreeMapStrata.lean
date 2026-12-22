module

public import Oka.HyperMapDegree
public import Oka.HyperDegreeStrata
public import Oka.CohomologyRowMapStrata

/-! Joint stratification for a cochain map on all E₂ rows and on its genuine derived direct image, and the version below any prescribed bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 175000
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
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)
variable (r : ProperTerms f L.obj)
variable {α : Type} {H : Y → α}

structure AdaptedDegree (f : X ⟶ Y) (φ : K ⟶ L) (k : Z ⟶ Y) (n : ℤ) : Prop where
  reduced : ∀ z : Z, IsReduced (Z.LocalRing z)
  source : UniversalDegree f K k n
  target : UniversalDegree f L k n
  constant : ∀ z w : Z, hyperCorank f φ (k.base z) n = hyperCorank f φ (k.base w) n

include p l q c in
theorem map_below (m : ℤ) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ r : P.Index, Stratum Y (P.level r.1) (P.piece r)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ r, (A r).Regular ∧ ConnectedSpace (A r).space ∧
          AnalyticDimension.PureDim (A r).space.A univ (P.pieceDim r) ∧
          ∀ n < m, AdaptedDegree f φ (A r).map n := by
  have d := (complex_general (prefix_terms p l m)).and
    (complex_general (prefix_terms q c m))
  obtain ⟨P,A,b,w,u,e⟩ := d.pieces (v.pair (hyper_corank_below p l q c φ m))
  refine ⟨P,A,b,fun i y a => (w i y a).mono fun _ h g => congrArg Prod.fst (h g),
    fun i => ⟨u i,(A i).connected_space (P.piece_connected i),b.pure (A i),fun n h =>
      ⟨(A i).reduced_space,?_,?_,?_⟩⟩⟩
  · exact universal_below p l (ComplexOn.restrict (prefix_terms p l m)
      (OpenPart.inclusion (A i).domain) (fun z => (e i _ z.property).1)) h
  · exact universal_below q c (ComplexOn.restrict (prefix_terms q c m)
      (OpenPart.inclusion (A i).domain) (fun z => (e i _ z.property).2)) h
  · intro z x
    exact congrFun (congrArg Prod.snd (w.constant i
      ((A i).range_map.le (mem_range_self z)) ((A i).range_map.le (mem_range_self x)))) ⟨n,h⟩

include t r in
theorem map_all (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ r : P.Index, Stratum Y (P.level r.1) (P.piece r)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ r, (A r).Regular ∧ ConnectedSpace (A r).space ∧
          AnalyticDimension.PureDim (A r).space.A univ (P.pieceDim r) ∧
          Row.AdaptedMap f φ.hom (A r).map ∧ ∀ n, AdaptedDegree f φ (A r).map n := by
  have d := (plus_general t).and (plus_general r)
  obtain ⟨P,A,b,w,u,e⟩ := d.pieces (v.pair ((Row.ranks_stratified t r φ.hom).pair
    (hyper_corank_stratified t.proper t.coherent φ r)))
  refine ⟨P,A,b,fun i y a => (w i y a).mono fun _ h g => congrArg Prod.fst (h g),?_⟩
  intro i
  have a := adapt_plus t (A i) (fun z h => (e i z h).1)
  have b' := adapt_plus r (A i) (fun z h => (e i z h).2)
  have h (z x : (A i).space) := congrArg Prod.snd (w.constant i
    ((A i).range_map.le (mem_range_self z)) ((A i).range_map.le (mem_range_self x)))
  exact ⟨u i,(A i).connected_space (P.piece_connected i),b.pure (A i),
    ⟨a.rows,b'.rows,fun z x => congrArg Prod.fst (h z x)⟩,fun n =>
    ⟨(A i).reduced_space,ComplexOn.universal t a.groups n,
      ComplexOn.universal r b'.groups n,fun z x => congrFun (congrArg Prod.snd (h z x)) n⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology
