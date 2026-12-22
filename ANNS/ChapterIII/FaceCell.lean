module

public import ANNS.ChapterIII.FaceDisk
public import ANNS.ChapterI.CWSimplicial

/-! # Characteristic maps from the simplices of a triangulation

A closed simplex receives a disk parameterization. The open ball maps onto
the stratum of points carried by the whole face, the sphere onto its complement.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace CWBridge

open Metric FaceDisk

abbrev SFace (K : PreAbstractSimplicialComplex ι) (n : ℕ) :=
  {s : Finset ι // s ∈ K.faces ∧ s.card = n + 1}

variable {n : ℕ}

def patch (T : Triangulation X ι) (s : Finset ι) :=
  {x : X | (T.homeomorph x).val ∈ closedFace s}

def stratum (T : Triangulation X ι) (s : Finset ι) :=
  {x : X | Carried (T.homeomorph x).val s}

def coords (T : Triangulation X ι) {s : Finset ι} (hs : s ∈ T.complex.faces) :
    patch T s ≃ₜ closedFace s where
  toFun x := ⟨(T.homeomorph x.val).val,x.property⟩
  invFun z := ⟨T.homeomorph.symm ⟨z.val,s,hs,z.property⟩,by
    show T.homeomorph.symm _ ∈ patch T s
    simp only [patch,mem_ofPred_eq,Homeomorph.apply_symm_apply]
    exact z.property⟩
  left_inv x := Subtype.ext (T.homeomorph.symm_apply_apply _)
  right_inv z := Subtype.ext (congrArg (fun y : realization T.complex => y.val) (T.homeomorph.apply_symm_apply ⟨z.val,s,hs,z.property⟩))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp (T.homeomorph.continuous.comp continuous_subtypeVal)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply T.homeomorph.symm.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_subtypeVal

structure CellMap (T : Triangulation X ι) (s : SFace T.complex n) where
  equiv : PartialEquiv (Fin n → ℝ) X
  source : equiv.source = ball 0 1
  target : equiv.target = stratum T s.val
  continuous : ContinuousOn equiv (disk n)
  inverse : ContinuousOn equiv.symm equiv.target
  image : equiv '' disk n = patch T s.val
  rim : ∀ v ∈ sphere 0 1, equiv v ∉ stratum T s.val

theorem exists_map (T : Triangulation X ι) (s : SFace T.complex n) :
    Nonempty (CellMap T s) := by
  obtain ⟨p,hp⟩ := exists_chart s.property.2
  let e := p.trans (coords T s.property.1).symm
  have he (v : disk n) : v.val ∈ ball 0 1 ↔ (e v).val ∈ stratum T s.val := by
    change _ ↔ Carried (coords T s.property.1 (e v)).val s.val
    simp only [e,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
    exact hp v
  let f (v : Fin n → ℝ) := if h : v ∈ disk n then (e ⟨v,h⟩).val else
    (e ⟨0,mem_closedBall_self zero_le_one⟩).val
  let g (x : X) := if h : x ∈ patch T s.val then (e.symm ⟨x,h⟩).val else 0
  have hf (v : Fin n → ℝ) (h : v ∈ disk n) : f v = (e ⟨v,h⟩).val := by simp only [f,dite_eq_left h]
  have hg (x : X) (h : x ∈ patch T s.val) : g x = (e.symm ⟨x,h⟩).val := by simp [g,h]
  have hsub : stratum T s.val ⊆ patch T s.val := fun _ hx => hx.1
  refine ⟨⟨⟨f,g,ball 0 1,stratum T s.val,?_,?_,?_,?_⟩,rfl,rfl,?_,?_,?_,?_⟩⟩
  · intro v hv
    rw [hf _ (ball_subset_closedBall hv)]
    exact (he _).mp hv
  · intro x hx
    rw [hg _ (hsub hx),he]
    simpa using hx
  · intro v hv
    rw [hf _ (ball_subset_closedBall hv),hg _ (e _).property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v,ball_subset_closedBall hv⟩)
  · intro x hx
    rw [hg _ (hsub hx),hf _ (e.symm _).property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hsub hx⟩)
  · change ContinuousOn f (disk n)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp e.continuous).congr (fun v => (hf _ v.property).symm)
  · change ContinuousOn g (stratum T s.val)
    refine ContinuousOn.mono ?_ hsub
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp e.symm.continuous).congr (fun x => (hg _ x.property).symm)
  · change f '' disk n = patch T s.val
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [hf _ hv]
      exact (e _).property
    · intro hx
      refine ⟨_,(e.symm ⟨x,hx⟩).property,?_⟩
      rw [hf _ (e.symm _).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  · intro v hv
    change f _ ∉ _
    rw [hf _ (sphere_subset_closedBall hv),← he]
    exact fun h => disjoint_left.mp sphere_disjoint_ball hv h

def cm (T : Triangulation X ι) (s : SFace T.complex n) : CellMap T s :=
  Classical.choice (exists_map T s)

theorem cm_open (T : Triangulation X ι) (s : SFace T.complex n) :
    (cm T s).equiv '' ball 0 1 = stratum T s.val := by
  rw [← (cm T s).source,PartialEquiv.image_source_eq_target,(cm T s).target]

end CWBridge
end ANNS.ChapterIII.Triangulations
