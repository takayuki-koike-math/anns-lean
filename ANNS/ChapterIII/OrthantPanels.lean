module

public import ANNS.ChapterIII.OrthantBound

/-! # Locally finite closed simplices in a relative simplicial complement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Orthant

open Prism

variable {D : Set ι} {t r : Finset ι} {x y : ι → ℝ}


def Part (T : Triangulation X ι) (D : Set ι) := {x | Live D (T.homeomorph x).val}

variable [LinearOrder ι] {s u : Finset (Label ι)} {w z : Label ι → ℝ}

variable (T : Triangulation X ι) (D : Set ι)

def Panels := {s : Finset (Label ι) | Valid D s ∧ ∃ t ∈ T.complex.faces, Above t s}

def old (p : Panels T D) : T.complex.faces :=
  ⟨_,p.property.2.choose_spec.1⟩

theorem old_above (p : Panels T D) : Above (old T D p).val p.val := p.property.2.choose_spec.2

def point (p : Panels T D) (w : closedFace p.val) : Part T D := by
  let y : realization T.complex :=
    ⟨_,_,(old T D p).property,project_mem p.property.1 (old_above T D p) w.property⟩
  refine ⟨T.homeomorph.symm y,?_⟩
  change Live D (T.homeomorph _).val
  rw [Homeomorph.apply_symm_apply]
  exact project_live p.property.1 (old_above T D p) w.property

theorem point_value (p : Panels T D) (w : closedFace p.val) :
    (T.homeomorph (point T D p w).val).val = project D (old T D p).val p.val w.val := by
  unfold point
  simp

theorem continuous_point (p : Panels T D) : Continuous (point T D p) :=
  (T.homeomorph.symm.continuous.comp
    ((project_continuous p.property.1 (old_above T D p)).subtype_mk _)).subtype_mk _

theorem covers (x : Part T D) : ∃ p w, point T D p w = x := by
  obtain ⟨t,ht,hx⟩ := (T.homeomorph x.val).property
  obtain ⟨s,w,hs,ha,hw,he⟩ := project_surjective hx x.property
  let p : Panels T D := ⟨s,hs,t,ht,ha⟩
  refine ⟨p,⟨w,hw⟩,Subtype.ext (T.homeomorph.injective (Subtype.ext ?_))⟩
  rw [point_value]
  exact ((projected_unique p.property.1 hs (old_above T D p) ha hw hw).mpr rfl).trans he

theorem locally_finite : LocallyFinite (fun p => range (point T D p)) := by
  let f (y : Part T D) := T.homeomorph y.val
  have hc : Continuous f := T.homeomorph.continuous.comp continuous_subtypeVal
  intro x
  obtain ⟨i,hi,hp⟩ := x.property
  obtain ⟨ε,hε,he⟩ := exists_between hp
  let V := {y : Part T D | ε < (f y).val i}
  have hV : V ∈ 𝓝 x := (isOpen_lt continuous_const
    ((continuous_apply i).comp (continuous_subtypeVal.comp hc))).mem_nhds he
  obtain ⟨U,hU,hf⟩ := T.locallyFinite.preimage_continuous hc x
  let F (t : T.complex.faces) := (finite_box t.val ⌈1/ε+1⌉₊).toFinset.powerset
  have h := hf.biUnion (t := fun t => (F t : Set (Finset (Label ι))))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨U ∩ V,Filter.inter_mem hU hV,
    (h.preimage (f := fun p : Panels T D => p.val) Subtype.val_injective.injOn).subset ?_⟩
  rintro p ⟨_,⟨z,rfl⟩,hu,hv⟩
  have hm : (f (point T D p z)).val ∈ closedFace (old T D p).val := by
    unfold f
    rw [point_value]
    exact project_mem p.property.1 (old_above T D p) z.property
  change ε < (T.homeomorph (point T D p z).val).val i at hv
  rw [point_value] at hv
  have hb := bounded p.property.1 (old_above T D p) z.property hi hε hv.le
  exact mem_iUnion₂.mpr ⟨old T D p,⟨_,hm,hu⟩,Finset.mem_powerset.mpr
    (fun _ ht => (finite_box _ _).mem_toFinset.mpr (hb _ ht))⟩

end Orthant
end ANNS.ChapterIII.Triangulations
