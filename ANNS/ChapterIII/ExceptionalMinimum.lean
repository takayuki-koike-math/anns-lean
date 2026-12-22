module

public import ANNS.ChapterIII.ExceptionalOpen

/-! # ANNS III.2.186–187. Stabilization on a compact set and contraction in a neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

/-- Hypotheses on A in III.2.186. The dimension is taken in the reduced structure. -/
structure Candidate (R : LocRingSpC) (A : Set R.space) : Prop where
  nonempty : A.Nonempty
  compact : IsCompact A
  analytic : AnalyticSubset R A
  positive : ∀ Z ∈ Components.components R A, 0 < Dimension.dim (vanishing R Z).object

/-- The cofinality property used below. The degree one condition is stated
    separately from strong 1-convexity. -/
def Basis (R : LocRingSpC) (A : Set R.space) : Prop :=
  ∀ V : Opens R.space, A ⊆ V → ∃ U : Opens R.space,
    U ≤ V ∧ A ⊆ U ∧ FiniteDegree (R.restrict U) 1

include h in
theorem Candidate.contained (p : Candidate R A) (s : A ⊆ U) : A ⊆ locus R U := by
  intro x hx
  obtain ⟨Z,b,t⟩ := mem_sUnion.mp ((Components.cover h p.analytic).ge hx)
  have c := p.compact.of_isClosed_subset (analytic_closed b.1.1) b.1.2.2
  exact subset_locus h (b.1.2.2.trans s) c b.1.1 b.1.2.1
    ((positive_iff_infinite h b.1.1 c).mp (p.positive Z b)) t

theorem locus_properties (m : IsComplexManifold R)
    (d : FiniteDegree (R.restrict U) 1) :
    IsCompact (locus R U) ∧ AnalyticSubset R (locus R U) := by
  have b := example_2_3_open m U
  have k := example_2_31_i b
  obtain ⟨T,f,p⟩ := contract b d
  unfold locus
  rw [p.locus k]
  exact ⟨p.compact.image continuous_subtypeVal, image_compact (LocRingSpC.inclusion R U)
    k (example_2_31_i m) (p.analytic k) p.compact⟩

/-- Use the well-founded order on traces, with a *fixed* initial compact
    locus. There is no countability or connectedness condition on the basis. -/
theorem minimum (m : IsComplexManifold R) (p : Candidate R A) (b : Basis R A)
    (V : Opens R.space) (s : A ⊆ V) :
    ∃ U : Opens R.space, U ≤ V ∧ A ⊆ U ∧ FiniteDegree (R.restrict U) 1 ∧ locus R U = A := by
  let h := example_2_31_i m
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  obtain ⟨W,l,t,d⟩ := b V s
  have c := (locus_properties m (U := W) d).1
  let P : Set (Set R.space) := {Z | ∃ U : Opens R.space, U ≤ W ∧ A ⊆ U ∧
    FiniteDegree (R.restrict U) 1 ∧ locus R U = Z}
  have w := Oka.Grauert.AnalyticSets.wellFounded (ThickModel.atlas h) c
  obtain ⟨_,⟨U,u,a,q,rfl⟩,r⟩ := w.has_min P ⟨_,W,le_rfl,t,d,rfl⟩
  refine ⟨U,u.trans l,a,q,Subset.antisymm ?_ (p.contained h a)⟩
  intro x hx
  by_contra e
  let N : Opens R.space := ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩
  have y : A ⊆ (U ⊓ N : Opens R.space) := fun z hz =>
    ⟨a hz,fun j => e ((show z = x from j) ▸ hz)⟩
  obtain ⟨B,i,g,f⟩ := b _ y
  have o : B ≤ U := i.trans inf_le_left
  apply r (locus R B) ⟨B,o.trans u,g,f,rfl⟩
  refine ⟨(ThickModel.analytic_iff h).mp (locus_properties m (U := B) f).2,
    locus_mono h o, fun j => ?_⟩
  exact (i (locus_subset R B (j ⟨hx,locus_mono h u hx⟩))).2 rfl

/-- There is such a local contraction inside every prescribed neighbourhood. -/
theorem contract_near (m : IsComplexManifold R) (p : Candidate R A) (b : Basis R A)
    (V : Opens R.space) (s : A ⊆ V) :
    ∃ U : Opens R.space, U ≤ V ∧ A ⊆ U ∧ ∃ (T : LocRingSpC) (f : R.restrict U ⟶ T),
      IsContraction f ∧ exceptional f = (Subtype.val : U → R.space) ⁻¹' A := by
  obtain ⟨U,l,t,d,e⟩ := minimum m p b V s
  obtain ⟨T,f,q⟩ := contract (example_2_3_open m U) d
  refine ⟨U,l,t,T,f,q,?_⟩
  have a : (Subtype.val : U → R.space) '' exceptional f = A := by
    rw [← q.locus (open_complex (example_2_31_i m) U)]
    exact e
  rw [← a,preimage_image_eq _ Subtype.val_injective]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional
