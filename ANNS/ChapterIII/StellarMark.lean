module

public import ANNS.ChapterIII.StellarSimplex

/-! # A locally finite triangulation containing any given finite set as vertices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Stellar

variable {s : Finset ι} {p x : ι → ℝ}

theorem continuous_height (hp : Carried p s) : Continuous (height hp) := by
  let f := fun i (x : ι → ℝ) => x i / p i
  have h : height hp = s.inf' hp.nonempty f := by
    funext x
    rw [Finset.inf'_apply]
    rfl
  rw [h]
  exact Continuous.finset_inf' _ fun i _ => (continuous_apply i).div_const _

theorem continuous_lift (hp : Carried p s) : Continuous (lift hp) := by
  apply continuous_pi
  rintro (_ | i)
  · exact continuous_height hp
  · exact (continuous_apply i).sub ((continuous_height hp).mul continuous_const)

theorem continuous_collapse (p : ι → ℝ) : Continuous (collapse p) :=
  continuous_pi fun i => (continuous_apply (some i)).add
    ((continuous_apply none).mul continuous_const)

def realizationEquiv (K : PreAbstractSimplicialComplex ι) (hp : Carried p s) :
    realization K ≃ₜ realization (subdivision K s) where
  toFun x := ⟨lift hp x.val, lift_mem hp x.property⟩
  invFun y := ⟨collapse p y.val, collapse_mem hp y.property⟩
  left_inv x := Subtype.ext (collapse_lift hp x.val)
  right_inv y := Subtype.ext (lift_collapse hp y.property)
  continuous_toFun := ((continuous_lift hp).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_collapse p).comp continuous_subtypeVal).subtype_mk _

theorem locallyFinite (hp : Carried p s) (h : LocallyFinite (closedFaceIn K)) :
    LocallyFinite (closedFaceIn (subdivision K s)) := by
  let e := realizationEquiv K hp
  intro y
  obtain ⟨U,hU,hf⟩ := h (e.symm y)
  let F : Set K.faces := {t | (closedFaceIn K t ∩ U).Nonempty}
  have hF : F.Finite := hf
  have hu := hF.biUnion (t := fun t : K.faces => ((Finset.insertNone t.val).powerset : Set (Finset (Option ι))))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨e.symm ⁻¹' U,e.symm.continuous.continuousAt.preimage_mem_nhds hU,
    (hu.preimage (f := fun z : (subdivision K s).faces => z.val)
      Subtype.val_injective.injOn).subset ?_⟩
  rintro u ⟨z,hz,hzU⟩
  obtain ⟨t,ht,hu,hs⟩ := u.property.2.2
  exact mem_iUnion₂.mpr ⟨⟨t,ht⟩,⟨e.symm z,collapses hp hz hu hs,hzU⟩,
    Finset.mem_powerset.mpr hu⟩

theorem height_self (hp : Carried p s) : height hp p = 1 := by
  obtain ⟨i,hi,e⟩ := attains hp p
  exact mul_right_cancel₀ (hp.2 _ hi).ne' (e.trans (one_mul _).symm)

theorem lift_self (hp : Carried p s) : lift hp p ∈ closedFace {none} := by
  refine ⟨(lift_closed hp hp.1).1,?_,by simp [lift,height_self hp]⟩
  rintro (_ | i) h
  · simp at h
  · simp [lift,height_self hp]

theorem lift_old (hp : Carried p s) {j : ι} (hx : x ∈ closedFace {j}) (hne : p ≠ x) :
    lift hp x ∈ closedFace {some j} := by
  have e : height hp x = 0 := (height_nonneg hp hx).eq_or_lt.elim Eq.symm fun h =>
    (hne (single_unique (closedFace_mono (support_subset hp hx h) hp.1) hx)).elim
  refine ⟨(lift_closed hp hx).1,?_,by simpa [lift,e] using hx.2.2⟩
  rintro (_ | i) h
  · exact e
  · simpa [lift,e] using hx.2.1 i (by simpa using h)

end Stellar

/-- Every point of the prescribed finite set is a vertex of the same
triangulation. No compactness, connectedness, or manifold hypothesis. -/
theorem mark_points (h : Triangulable X) {S : Set X} (hS : S.Finite) :
    ∃ ι : Type, ∃ T : Triangulation X ι, ∀ x ∈ S, ∃ i : ι, (T.homeomorph x).val ∈ closedFace {i} := by
  induction S,hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨ι,⟨T⟩⟩ := h
    exact ⟨ι,T,fun _ hx => hx.elim⟩
  | @insert p S hn _ ih =>
    obtain ⟨ι,T,hT⟩ := ih
    obtain ⟨s,_,hp⟩ := exists_face (T.homeomorph p).property
    let T' : Triangulation X (Option ι) :=
      ⟨_,T.homeomorph.trans (Stellar.realizationEquiv T.complex hp),
        Stellar.locallyFinite hp T.locallyFinite⟩
    refine ⟨_,T',?_⟩
    rintro x (rfl | hx)
    · exact ⟨none,Stellar.lift_self hp⟩
    obtain ⟨i,hi⟩ := hT x hx
    exact ⟨some i,Stellar.lift_old hp hi (fun e =>
      hn ((T.homeomorph.injective (Subtype.ext e)).symm ▸ hx))⟩

end ANNS.ChapterIII.Triangulations
