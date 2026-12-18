module

public import ANNS.ChapterIII.ComposeModifications
public import ANNS.ChapterIII.ModificationPull
public import ANNS.ChapterIII.AnalyticSingleton
public import ANNS.ChapterIII.AnalyticGermTest

/-! # ANNS III.2.69. Combining finite sets of exceptional values under composition, including contracted points. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Branches

theorem empty_analytic (R : LocRingSpC) : AnalyticSubset R ∅ := by
  intro x
  refine ⟨⊤,trivial,1,fun _ ↦ 1,fun y ↦ ⟨fun h ↦ False.elim h,fun h ↦ ?_⟩⟩
  exact False.elim (one_ne_zero ((map_one (R.value y)).symm.trans (h 0)))

theorem one_analytic (h : IsComplexSpace R) (p : R.space) : AnalyticSubset R {p} := by
  let := h.hausdorff
  apply analytic_all.mpr
  intro x
  by_cases e : x = p
  · subst x; exact Dimension.singleton_germ h p
  have he : setGerm R x {p} = setGerm R x ∅ := by
    apply setGerm_eq.mpr
    filter_upwards [isClosed_singleton.isOpen_compl.eventually_mem
      (show x ∈ ({p} : Set R.space)ᶜ from e)] with y hy
    exact ⟨fun he ↦ False.elim (hy he),fun he ↦ False.elim he⟩
  rw [he]
  exact analytic_all.mp (empty_analytic R) x

theorem finite_analytic (h : IsComplexSpace R) (ha : A.Finite) : AnalyticSubset R A := by
  induction A,ha using Set.Finite.induction_on with
  | empty => exact empty_analytic _
  | @insert p S _ _ ih =>
    rw [← singleton_union]
    exact analytic_union (one_analytic h p) ih

variable {B : Set T.space}

theorem Over.image_complement (f : Over φ A) (hb : Dense Bᶜ) :
    Dense (A ∪ φ.val.base '' B)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨x,hx,hm⟩ := f.downstairs.inter_open_nonempty V hv hn
  have ho : IsOpen (φ.val.base ⁻¹' (V ∩ Aᶜ)) :=
    (hv.inter (analytic_closed f.analytic).isOpen_compl).preimage φ.val.base.hom.continuous
  obtain ⟨z,⟨hz,ha⟩,hB⟩ := hb.inter_open_nonempty _ ho
    ((show (V ∩ Aᶜ).Nonempty from ⟨x,hx,hm⟩).preimage f.onto)
  refine ⟨φ.val.base z,hz,fun e ↦ e.elim ha ?_⟩
  rintro ⟨u,hu,he⟩
  exact hB (f.away.injective ha he.symm ▸ hu)

theorem Over.comp_finite (g : Over ψ B) (f : Over φ A) (hb : B.Finite) :
    Over (ψ ≫ φ) (A ∪ φ.val.base '' B) :=
  g.comp f (analytic_union f.analytic (finite_analytic f.target (hb.image _)))
    (f.image_complement g.downstairs) subset_union_left (fun _ h ↦ Or.inr ⟨_,h,rfl⟩)

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
