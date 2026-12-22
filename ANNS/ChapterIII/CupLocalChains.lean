module

public import ANNS.ChapterIII.CupSmallCycles

/-! # Supports and boundaries of charted integral chains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace LocalChains
open ChartedSubdivision SubcomplexChains

abbrev C (A : Atlas M) (p : ℕ) := Chain (Space A) p

def loc (A : Atlas M) (U : Set M) (p : ℕ) : Submodule ℤ (C A p) :=
  chains ((SmallSingular.inSubset M U).preimage (charted A).ι) p

abbrev d (p : ℕ) : C A (p+1) →ₗ[ℤ] C A p :=
  ((integerComplex (Space A)).d (p+1) p).hom

abbrev ev {F : Type} [Ring F] (v : Cochain (Space A) F p) : C A p →ₗ[ℤ] F :=
  (functionEquiv (Space A) F p).symm v

theorem ev_gen {F : Type} [Ring F] (v : Cochain (Space A) F p) (s : (Space A) _⦋p⦌) :
    ev v (generator s) = v s := functionEquiv_symm_generator _ _ _ _ _

theorem dd (z : C A (p+2)) : d p (d (p+1) z) = 0 :=
  congrArg (fun f : (integerComplex (Space A)).X (p+2) ⟶ (integerComplex (Space A)).X p =>
    f.hom z) ((integerComplex (Space A)).d_comp_d _ _ _)

theorem closed_succ (z : C A (p+1)) : NoBoundary z ↔ d p z = 0 := by
  constructor
  · intro h
    exact h p rfl
  · intro h m e
    obtain rfl := Nat.succ.inj e
    exact h

theorem closed_d (z : C A (p+1)) : NoBoundary (d p z) := by
  cases p with
  | zero => intro m e; omega
  | succ p => exact (closed_succ _).mpr (dd z)

variable {U V : Set M} {z : C A p}

theorem loc_d {z : C A (p+1)} (h : z ∈ loc A U (p+1)) :
    d p z ∈ loc A U p := boundary_mem _ _ _ h

theorem loc_span (A : Atlas M) (U : Set M) (p : ℕ) :
    loc A U p = SimplicialChains.supported (Space A) p
      (fun s => ∀ x,s.val.down.hom x ∈ U) := by
  rw [loc,← SimplicialChains.supported_subcomplex]
  apply congrArg (SimplicialChains.supported (Space A) p)
  funext s
  exact propext (SmallSingular.mem_inSubset_iff M U _ s.val)

theorem loc_le {P : Submodule ℤ (C A p)} (h : ∀ s : (Space A) _⦋p⦌,
    (∀ x,s.val.down.hom x ∈ U) → generator s ∈ P) : loc A U p ≤ P := by
  rw [loc_span]
  exact SimplicialChains.supported_le _ _ _ _ h

theorem gen_loc {s : (Space A) _⦋p⦌} (h : ∀ x,s.val.down.hom x ∈ U) :
    generator s ∈ loc A U p := by
  rw [loc_span]
  exact SimplicialChains.generator_supported _ _ _ h

theorem mono (h : U ⊆ V) : loc A U p ≤ loc A V p :=
  loc_le fun _ hs => gen_loc fun x => h (hs x)

theorem loc_all (z : C A p) : z ∈ loc A univ p :=
  ANNS.SimplicialCochains.chains_mem_of_generators (Space A) p (loc A univ p)
    (fun _ => gen_loc fun _ => trivial) z

theorem loc_empty (h : z ∈ loc A ∅ p) : z = 0 := by
  have hh : loc A ∅ p ≤ ⊥ := loc_le fun _ hs => False.elim (hs (ULift.up (toStandard p (SimplexCurrents.vertex p 0))))
  exact hh h

theorem loc_inter (hu : z ∈ loc A U p) (hv : z ∈ loc A V p) : z ∈ loc A (U ∩ V) p := by
  let S := (SmallSingular.inSubset M U).preimage (charted A).ι
  let r := (degreeRetraction S (ModuleCat.of ℤ (ULift.{0} ℤ)) p).hom
  let i := ((inclusion S).f p).hom
  have hz : i (r z) = z := by
    obtain ⟨y,rfl⟩ := hu
    have he : r (i y) = y := congrArg (fun f : (integerComplex (S : SSet)).X p ⟶
      (integerComplex (S : SSet)).X p => f.hom y) (inclusion_retraction S _ p)
    exact congrArg i he
  suffices hl : loc A V p ≤ (loc A (U ∩ V) p).comap (i.comp r) by
    exact hz ▸ (show i (r z) ∈ loc A (U ∩ V) p from hl hv)
  apply loc_le
  intro s hs
  change i ((degreeRetraction S (ModuleCat.of ℤ (ULift.{0} ℤ)) p).hom
    (SimplicialChains.generator (Space A) s)) ∈ loc A (U ∩ V) p
  rw [degreeRetraction_generator]
  split_ifs with h
  · change SimplicialChains.pushforward S.ι p (SimplicialChains.generator (S : SSet) ⟨s,h⟩) ∈ loc A (U ∩ V) p
    rw [SimplicialChains.pushforward_generator]
    exact gen_loc (s:=s) fun x => ⟨(SmallSingular.mem_inSubset_iff M U _ s.val).mp h x,hs x⟩
  · rw [map_zero]
    exact Submodule.zero_mem _

theorem compact_carrier (h : z ∈ loc A U p) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ z ∈ loc A K p := by
  let P : Submodule ℤ (C A p) := {
    carrier := {w | ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ w ∈ loc A K p}
    zero_mem' := ⟨∅,isCompact_empty,empty_subset _,Submodule.zero_mem _⟩
    add_mem' := by
      rintro _ _ ⟨K,hK,e,x⟩ ⟨L,hL,f,y⟩
      exact ⟨K ∪ L,hK.union hL,union_subset e f,Submodule.add_mem _
        (mono subset_union_left x) (mono subset_union_right y)⟩
    smul_mem' := by
      rintro m _ ⟨K,hK,e,x⟩
      exact ⟨K,hK,e,Submodule.smul_mem _ m x⟩ }
  suffices hu : loc A U p ≤ P from hu h
  apply loc_le
  intro s hs
  let f := (diagram A).param s
  have hc : IsCompact (f '' simplex p) :=
    (simplex_isCompact p).image_of_continuousOn ((diagram A).continuous (charted_diagram A))
  refine ⟨f '' simplex p,hc,?_,gen_loc fun x => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have he : f x = _ := param_eq s ⟨x,hx⟩
    exact he.symm ▸ hs (ULift.up (toStandard p ⟨x,hx⟩))
  · exact ⟨_,(fromStandard p x.down).property,((realize s).choose_spec.2.2 x).symm⟩

end LocalChains
end ANNS.ChapterIII.IntersectionCup
