module

public import ANNS.ChapterII.GermArithmetic

/-! # ANNS II.3.63(ii). Correcting the difference of two lifts using softness -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable {S : ShortComplex (SheafOfModules.{u} R)} {K : Set X}

theorem local_lifts {F G : SheafOfModules.{u} R} (g : F ⟶ G) [Epi g]
    {s : Family R G} (hs : (rule R G).Along K s) (x : K) :
    ∃ (U : Set X) (r : Family R F), x.val ∈ U ∧ IsOpen U ∧
      ∀ y ∈ U, (rule R F).valid y r ∧ (y ∈ K → mapFamily R g r y = s y) := by
  obtain ⟨a,ha,he⟩ := hs x.val x.property
  obtain ⟨z,hz⟩ := (epi_iff_surjective_stalkMap g).mp inferInstance x.val (a x.val)
  obtain ⟨r,hr,hrx⟩ := represent_at R (F := F) x.val z
  have hm : mapFamily R g r x.val = a x.val :=
    (congrArg (stalkMap R x.val g).hom hrx).trans hz
  have hn := (rule R G).unique (map_valid R g hr) ha hm
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (((rule R F).open_valid hr).and (hn.and he))
  exact ⟨U,r,hx,ho,fun y hy ↦ ⟨(hu hy).1,fun h ↦ (hu hy).2.1.trans ((hu hy).2.2 h)⟩⟩

theorem kernel_along (h : S.ShortExact) {d : Family R S.X₂}
    (hd : (rule R S.X₂).Along K d) (hz : ∀ x ∈ K, mapFamily R S.g d x = 0) :
    ∃ a, (rule R S.X₁).Along K a ∧ ∀ x ∈ K, mapFamily R S.f a x = d x := by
  classical
  have he (x : X) (hx : x ∈ K) : ∃ b, (stalkMap R x S.f).hom b = d x :=
    (ShortComplex.moduleCat_exact_iff _).mp ((exact_iff_stalkFunctor_map_exact S).mp h.exact x)
      _ (hz x hx)
  let a : Family R S.X₁ := fun x ↦ if hx : x ∈ K then (he x hx).choose else 0
  have ha (x : X) (hx : x ∈ K) : mapFamily R S.f a x = d x := by
    unfold mapFamily a
    rw [dite_eq_left hx]
    exact (he x hx).choose_spec
  have := h.mono_f
  exact ⟨a,along_of_mono R S.f (hd.restrict (Set.Subset.refl _) (fun x hx ↦ (ha x hx).symm)),ha⟩

theorem correct_lift [ParacompactSpace X] [T2Space X] (h : S.ShortExact)
    (soft : IsSoft R S.X₁) {L D : Set X} (hd : IsClosed D) (hl : IsClosed L)
    (s : Family R S.X₃) (r t : Family R S.X₂)
    (hr : (rule R S.X₂).Good (fun x b ↦ (stalkMap R x S.g).hom b = s x) D r)
    (ht : (rule R S.X₂).Good (fun x b ↦ (stalkMap R x S.g).hom b = s x) L t) :
    ∃ v, (rule R S.X₂).Good (fun x b ↦ (stalkMap R x S.g).hom b = s x) D v ∧
      ∀ x ∈ D ∩ L, v x = t x := by
  have hal : (rule R S.X₂).Along (D ∩ L) (r-t) :=
    sub_along R (hr.1.restrict Set.inter_subset_left (fun _ _ ↦ rfl))
      (ht.1.restrict Set.inter_subset_right (fun _ _ ↦ rfl))
  have hz : ∀ x ∈ D ∩ L, mapFamily R S.g (r-t) x = 0 := by
    intro x hx
    rw [mapFamily,Pi.sub_apply,map_sub,hr.2 x hx.1,ht.2 x hx.2,sub_self]
  obtain ⟨a,ha,he⟩ := kernel_along R h hal hz
  obtain ⟨b,hb⟩ := soft_extend R S.X₁ soft (hd.inter hl) ha
  let c := mapFamily R S.f (family R S.X₁ b)
  have hc : (rule R S.X₂).Along D c := (rule R S.X₂).along_of_valid
    (fun x _ ↦ map_valid R S.f (valid_family R S.X₁ b x trivial))
  refine ⟨r-c,⟨sub_along R hr.1 hc,?_⟩,?_⟩
  · intro x hx
    have he' : (stalkMap R x S.g).hom (c x) = 0 :=
      (S.map (stalkFunctor R x)).moduleCat_zero_apply _
    rw [Pi.sub_apply,map_sub,he',sub_zero,hr.2 x hx]
  · intro x hx
    have hcx : c x = r x - t x :=
      (congrArg (stalkMap R x S.f).hom (hb x hx)).trans (he x hx)
    rw [Pi.sub_apply,hcx,sub_sub_cancel]

end SheafModules

end ANNS.ChapterII
