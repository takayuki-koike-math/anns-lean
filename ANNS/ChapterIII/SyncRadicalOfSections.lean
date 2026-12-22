module

public import ANNS.ChapterIII.SyncCompactExponent

/-! # ANNS III.2.71–72. When taking a radical commutes with sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

/-- A single stalkwise upper bound suffices on the whole open. -/
theorem BoundOn.sections {m : ℕ} (b : BoundOn A U m) :
    (radical A).onOpen U ^ m ≤ A.onOpen U := by
  intro z hz
  apply (A.onOpen_iff z).mpr
  intro p
  let g := QuotientCoherence.germAt R p.property
  have s : Ideal.map g ((radical A).onOpen U) ≤ (A.atPoint p.val).radical := by
    rw [← radical_stalk,Ideal.map_le_iff_le_comap]
    exact fun _ t => (radical A).germ_mem p.property t
  have t : Ideal.map g ((radical A).onOpen U ^ m) ≤ A.atPoint p.val := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono s m).trans (b p.val p.property)
  exact t (Ideal.mem_map_of_mem g hz)

theorem BoundOn.radical_sections {m : ℕ} (b : BoundOn A U m) :
    (radical A).onOpen U = (A.onOpen U).radical :=
  le_antisymm (fun _ z => ⟨m,b.sections (Ideal.pow_mem_pow z m)⟩) (on_open_le A U)

theorem relatively_compact_sections (h : IsComplexSpace R)
    (f : LocallyFinitelyGenerated A.asModule) (c : IsCompact (closure (U : Set R.space))) :
    (radical A).onOpen U = (A.onOpen U).radical := by
  obtain ⟨_,b⟩ := compact_bound h f c
  exact (b.subset subset_closure).radical_sections

theorem compact_support_bound (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact A.support) :
    ∃ m, ∀ V : Opens R.space, (radical A).onOpen V ^ m ≤ A.onOpen V ∧
      (radical A).onOpen V = (A.onOpen V).radical := by
  obtain ⟨m,b⟩ := compact_bound h f c
  refine ⟨m,fun V => ?_⟩
  have v : BoundOn A V m := by
    intro x _
    by_cases e : x ∈ A.support
    · exact b x e
    exact bound_off e m
  exact ⟨v.sections,v.radical_sections⟩

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
