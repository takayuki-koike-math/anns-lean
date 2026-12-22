module

public import ANNS.ChapterIII.LocalBlowFiniteTests
public import Mathlib.Data.Fintype.Basic

/-! # III.2.72. A necessary obstruction on one singular germ for every choice
of the compact resolutions. All comparisons on a window use that whole window. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened
variable {R : LocRingSpC} {W : Set R.space} {ι : Type}

namespace Chart

/-- Over the regular part no choice at all is needed. -/
theorem included_off {C D : Chart W} (u : C.region ≤ D.region)
    (off : ∀ x ∈ C.region, x ∉ W) : C.Included D := by
  have cm : LocallyRingedSpace.IsOpenImmersion C.map.val := by
    let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 C.top : C.top ⟶ C.top).val :=
      iso_open (Iso.refl _)
    have a := C.proper.away.test (𝟙 C.top)
      (fun x => off _ (C.inside x))
    rw [Category.id_comp] at a
    exact comp_open C.proj C.incl
  obtain ⟨T,j,hj,s,hp⟩ := D.proper.away
  let _ := comp_open (j ≫ D.proj) D.incl
  have t : range C.map.val.base ⊆ range ((j ≫ D.proj) ≫ D.incl).val.base := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := D.range_map.ge (u (C.inside x))
    have hy : D.map.val.base y ∉ W := e.symm ▸ off _ (C.inside x)
    obtain ⟨z,rfl⟩ := s.ge hy
    exact ⟨z,e⟩
  obtain ⟨a,ha,e⟩ := sub_open C.map _ t
  have p : (a ≫ j) ≫ D.map = C.map := by
    rw [Category.assoc,Chart.map,← Category.assoc j]
    exact e
  refine ⟨a ≫ j,comp_open _ _,p,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change D.map.val.base ((a ≫ j).val.base x) ∈ C.region
    rw [map_comp _ _ p]
    exact C.inside x
  intro hy
  obtain ⟨x,hx⟩ := C.range_map.ge hy
  exact ⟨x,D.injective_off (off _ hy) ((map_comp _ _ p x).trans hx)⟩

end Chart

namespace FiniteTests

/-- Finite log maps covering the compact sets, indexed by *any* set of tests.
No compatibility is asked for. -/
structure Samples (R : LocRingSpC) where
  index : Type
  chart : index → Chart (singular R)
  good : ∀ j, Good (chart j)
  cofinal : ∀ K : Set R.space, IsCompact K → ∃ j, K ⊆ (chart j).region

theorem samples_exist (h : IsComplexSpace R) (hr : Reduced R) :
    Nonempty (Samples R) := by
  let I := {K : Set R.space // IsCompact K}
  have one (k : I) : ∃ D : Chart (singular R), Good D ∧ k.val ⊆ D.region := by
    obtain ⟨U,v,⟨G,π,b⟩,_⟩ := Marked.CompactPart.finite_near h hr k.property
    let i := inclusion R U
    exact ⟨⟨_,G,i,π,inferInstance,chart_of_log i b⟩,b,v.trans (OpenLift.incl_range R U).ge⟩
  choose D d p using one
  exact ⟨⟨I,D,d,fun K k => ⟨⟨K,k⟩,p ⟨K,k⟩⟩⟩⟩

variable (s : Samples R)

/-- Restrict one of the independently chosen maps covering K to precisely U.
The threshold K may be enlarged independently at each point. -/
def Occurs (U : Opens R.space) (K : Set R.space) (C : Chart (singular R)) : Prop :=
  C.region = U ∧ ∃ j, K ⊆ (s.chart j).region ∧ C.Included (s.chart j)

/-- Different isomorphism classes on a fixed open. On equal regions full
inclusion is symmetric by Included.of_region. -/
def Escapes (U : Opens R.space) (K : Set R.space) : Prop :=
  ∃ f : ℕ → Chart (singular R), (∀ n, Occurs s U K (f n)) ∧
    ∀ m n, m < n → ¬ (f m).Included (f n)

theorem representatives {U : Opens R.space} {K : Set R.space} (e : ¬ Escapes s U K) :
    ∃ T : Finset (Chart (singular R)), (∀ C ∈ T, Occurs s U K C) ∧
      ∀ B, Occurs s U K B → ∃ C ∈ T, C.Included B := by
  by_contra! b
  apply e
  exact exists_seq_of_forall_finset_exists (Occurs s U K) (fun C B => ¬ C.Included B) b

theorem regular {U : Opens R.space} {K : Set R.space}
    (u : ∀ x ∈ U, x ∉ singular R) : ¬ Escapes s U K := by
  rintro ⟨f,h,b⟩
  apply b 0 1 Nat.zero_lt_one
  apply Chart.included_off
  · rw [(h 0).1,(h 1).1]
  rw [(h 0).1]
  exact u

/-- Only singular points need be tested. Neither a uniform bound on the
number of possibilities nor intermediate maps nor comparisons on larger
opens are assumed. -/
theorem of_no_escape (h : IsComplexSpace R) (hr : Reduced R)
    (a : ∀ x ∈ singular R, ∃ (U : Opens R.space) (K : Set R.space),
      x ∈ U ∧ IsCompact (closure (U : Set R.space)) ∧ IsCompact K ∧ ¬ Escapes s U K) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π := by
  have one (x : R.space) : ∃ (U : Opens R.space) (K : Set R.space),
      x ∈ U ∧ IsCompact (closure (U : Set R.space)) ∧ IsCompact K ∧ ¬ Escapes s U K := by
    by_cases e : x ∈ singular R
    · exact a x e
    obtain ⟨V,v,k⟩ := window h (isCompact_singleton (x := x))
    let U : Opens R.space := ⟨(V : Set R.space) ∩ (singular R)ᶜ,
      V.isOpen.inter (singular_closed R).isOpen_compl⟩
    exact ⟨U,∅,⟨v (mem_singleton _),e⟩,
      k.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
      isCompact_empty,regular s (fun _ hx => hx.2)⟩
  choose U K hx hu hk he using one
  choose T ht rep using fun x => representatives s (he x)
  have c : ∀ x : R.space, ∃ i, ∀ C ∈ (T i : Set (Chart (singular R))), x ∈ C.region := by
    intro x
    refine ⟨x,fun C hC => ?_⟩
    rw [(ht x C hC).1]
    exact hx x
  have b (J : Finset R.space) : ∃ D : Chart (singular R), Good D ∧
      ∀ i ∈ J, ∃ C ∈ (T i : Set (Chart (singular R))), C.Included D := by
    obtain ⟨j,hj⟩ := s.cofinal _ (J.finite_toSet.isCompact_biUnion
      (fun i _ => (hk i).union (hu i)))
    refine ⟨s.chart j,s.good j,fun i hi => ?_⟩
    have l : K i ∪ closure (U i : Set R.space) ⊆ (s.chart j).region :=
      fun y hy => hj (mem_iUnion₂.mpr ⟨i,hi,hy⟩)
    obtain ⟨B,_,w,t⟩ := cut (s.good j) (U i)
      (subset_closure.trans (subset_union_right.trans l))
    obtain ⟨C,hC,v⟩ := rep i B ⟨w,j,subset_union_left.trans l,t⟩
    exact ⟨C,hC,v.trans t⟩
  obtain ⟨G,π,g,d,_⟩ := resolve h hr (fun i => ↑(T i)) (fun i => (T i).finite_toSet) c b
  exact ⟨G,π,g,d⟩

/-- Without a global log modification there is a single singular point
at which infinitely many distinct restrictions persist on *every* fixed
relatively compact neighborhood, beyond any compact threshold. -/
theorem obstruction (h : IsComplexSpace R) (hr : Reduced R)
    (b : ¬ ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π) :
    ∃ x ∈ singular R, ∀ U : Opens R.space, x ∈ U →
      IsCompact (closure (U : Set R.space)) → ∀ K : Set R.space, IsCompact K → Escapes s U K := by
  by_contra! a
  apply b
  obtain ⟨G,π,g,_⟩ := of_no_escape s h hr (by
    intro x hx
    obtain ⟨U,hx,k,K,l,e⟩ := a x hx
    exact ⟨U,K,hx,k,l,e⟩)
  exact ⟨G,π,g⟩

end FiniteTests
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
