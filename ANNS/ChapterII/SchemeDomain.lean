module

public import ANNS.ChapterII.RingedOrigin
public import ANNS.ChapterI.HolomorphicNonNoetherian
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # ANNS II.3.109–110. Plane domains and schemes, germs and fibres -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open ANNS.HolomorphicGerm Functions Filter Topology
open scoped Manifold Classical

namespace Origin
variable {Ω : Opens ℂ}

/-- A scheme has a compact open neighborhood of every point. -/
theorem compact_open (S : Scheme) (x : S) :
    ∃ U : Set S, x ∈ U ∧ IsOpen U ∧ IsCompact U := by
  obtain ⟨W,hW,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (X := S) (U := ⊤) (x := x) trivial
  exact ⟨W,hx,W.isOpen,hW.isCompact⟩

/-- Compact open sets in any plane open subset are empty. -/
theorem no_compact_open {U : Set Ω} (ho : IsOpen U) (hc : IsCompact U) : U = ∅ := by
  by_contra hn
  have hi := hc.image (continuous_subtypeVal (p := fun z ↦ z ∈ Ω))
  have he := IsClopen.eq_univ ⟨hi.isClosed,Ω.isOpen.isOpenMap_subtypeVal _ ho⟩
    ((Set.ne_empty_iff_nonempty.mp hn).image _)
  exact noncompact_univ ℂ (he ▸ hi)

theorem no_scheme_homeomorph (hΩ : (Ω : Set ℂ).Nonempty) (S : Scheme) :
    ¬ Nonempty (S ≃ₜ Ω) := by
  rintro ⟨e⟩
  obtain ⟨z,hz⟩ := hΩ
  obtain ⟨U,hx,ho,hc⟩ := compact_open S (e.symm ⟨z,hz⟩)
  have h := no_compact_open (e.isOpenMap U ho) (hc.image e.continuous)
  exact (Set.ne_empty_iff_nonempty.mpr (Set.Nonempty.image e ⟨_,hx⟩)) h

theorem remark_3_109 (hΩ : (Ω : Set ℂ).Nonempty) (S : Scheme.{0}) :
    ¬ Nonempty (S.toLocallyRingedSpace ≅ (holomorphic Ω).lrs) := by
  rintro ⟨e⟩
  exact no_scheme_homeomorph hΩ S ⟨TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)⟩

theorem not_ringed_scheme (hΩ : (Ω : Set ℂ).Nonempty) (S : Scheme.{0}) :
    ¬ Nonempty (S.toRingedSpace ≅ (holomorphic Ω).lrs.toRingedSpace) := by
  rintro ⟨e⟩
  exact no_scheme_homeomorph hΩ S ⟨TopCat.homeoOfIso ((SheafedSpace.forget CommRingCat).mapIso e)⟩

/-- The actual holomorphic structure sheaf has the global-section ring
used in Exercise I.7. -/
def globalEquiv (Ω : Opens ℂ) :
    (holomorphic Ω).ring ⊤ ≃+* ANNS.HolomorphicFunctionRing.ring (Ω : Set ℂ) where
  toFun s := ⟨fun z ↦ s.val ⟨z,trivial⟩,by
    apply (ANNS.HolomorphicFunctionRing.mem_ring_iff_analytic Ω.isOpen _).mpr
    exact ⟨ambient s,fun x hx ↦ ambient_analytic (x := ⟨x,hx⟩) trivial s,
      fun z ↦ ambient_apply s ⟨z,trivial⟩⟩⟩
  invFun s := ⟨fun z ↦ s.val z.val,by
    obtain ⟨g,hg,he⟩ := (ANNS.HolomorphicFunctionRing.mem_ring_iff_analytic Ω.isOpen _).mp s.property
    exact TopCat.PrelocalPredicate.sheafifyOf (P := (holomorphic Ω).represents)
      ⟨fun z ↦ g z.val,fun z ↦ ⟨(good_iff g z.val).mpr (hg _ z.val.property).differentiableAt,
        he z.val⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem non_noetherian (hΩ : (Ω : Set ℂ).Nonempty) :
    ¬ IsNoetherianRing ((holomorphic Ω).ring ⊤) := by
  intro h
  exact ANNS.HolomorphicFunctionRing.not_noetherian Ω.isOpen hΩ
    (isNoetherianRing_of_ringEquiv _ (globalEquiv Ω))

/-- The natural evaluation from the inverse-image ring to the point
has a nonzero element in its kernel, the germ of z minus its value. -/
def pointEvaluation (x : Ω) : (inverseImage x).obj.obj (op ⊤) →+* ℂ :=
  (C.eval ()).hom.comp (((pointMap x).val.stalkMap ()).hom.comp (inverseEquiv x).toRingHom)

theorem remark_3_110 (x : Ω) : ∃ s : (inverseImage x).obj.obj (op ⊤),
    s ≠ 0 ∧ pointEvaluation x s = 0 := by
  let e := (inverseEquiv x).trans (analyticEquiv x)
  refine ⟨e.symm (w x.val),(map_ne_zero_iff _ e.symm.injective).mpr (w_irreducible _).ne_zero,?_⟩
  change C.eval () ((pointMap x).val.stalkMap () (inverseEquiv x (e.symm (w x.val)))) = 0
  rw [stalk_evaluation]
  change value x.val (e (e.symm (w x.val))) = _
  rw [e.apply_symm_apply,w,value_germ,sub_self]

def germEquiv (x : Ω) : (inverseImage x).obj.obj (op ⊤) ≃+* O x.val :=
  (inverseEquiv x).trans (analyticEquiv x)

theorem evaluation_germ (x : Ω) (s : (inverseImage x).obj.obj (op ⊤)) :
    pointEvaluation x s = value x.val (germEquiv x s) :=
  stalk_evaluation x (inverseEquiv x s)

theorem evaluation_onto (x : Ω) : Function.Surjective (pointEvaluation x) := by
  intro c
  refine ⟨(germEquiv x).symm (germ (f := fun _ ↦ c) analyticAt_const),?_⟩
  rw [evaluation_germ,RingEquiv.apply_symm_apply,value_germ]

/-- Exactly the multiples of the centered coordinate germ disappear. -/
theorem evaluation_zero_iff (x : Ω) (s : (inverseImage x).obj.obj (op ⊤)) :
    pointEvaluation x s = 0 ↔ w x.val ∣ germEquiv x s := by
  rw [evaluation_germ,← Ideal.mem_span_singleton,← (w_irreducible x.val).maximalIdeal_eq]
  change value x.val (germEquiv x s) = 0 ↔ ¬ IsUnit (germEquiv x s)
  rw [ANNS.HolomorphicGerm.unit_iff,not_not]

/-- The structure ring of the point is the quotient of ambient germs by
the kernel of the natural point map. -/
def fibreQuotient (x : Ω) :
    ((inverseImage x).obj.obj (op ⊤) ⧸ RingHom.ker (pointEvaluation x)) ≃+* C.ring ⊤ :=
  (RingHom.quotientKerEquivOfSurjective (evaluation_onto x)).trans
    (evalPoint ⊤ ⟨(),trivial⟩).symm

end Origin
end ANNS.ChapterII.Ringed
