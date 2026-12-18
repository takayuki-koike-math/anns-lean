module

public import ANNS.ChapterIII.RestrictedProjection

/-! # ANNS III.2.43. Open mapping and local triviality over the complement of the divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open Topology
variable {U : Set B}

omit [NormedSpace ℂ V] [NormedSpace ℂ B] in
theorem open_projection (h : ∀ p ∈ U, ∀ z ∈ Points π Z p, Lifts π Z z) :
    IsOpenMap (onBase π Z U) := by
  intro A hA
  obtain ⟨G,hg,rfl⟩ := isOpen_induced_iff.mp hA
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have he := h _ z.property.2 _ ⟨z.property.1,rfl⟩ (hg.eventually_mem hz)
  filter_upwards [continuous_subtypeVal.continuousAt.eventually he] with y hy
  obtain ⟨w,hw,hw'⟩ := hy
  exact ⟨⟨w,hw.1,by rw [hw.2]; exact y.property⟩,hw',Subtype.ext hw.2⟩

theorem LocalSheet.injective (h : LocalSheet π Z a) :
    ∃ G, IsOpen G ∧ a ∈ G ∧ InjOn π (Z ∩ G) := by
  obtain ⟨_,s,_,_,_,he⟩ := h
  obtain ⟨G,hs,ho,hg⟩ := mem_nhds_iff.mp he
  refine ⟨G,ho,hg,fun z hz w hw e ↦ ?_⟩
  have h1 : s (π z) = z := hs hz.2 hz.1
  exact h1.symm.trans ((congrArg s e).trans (hs hw.2 hw.1))

theorem projection_local (h : ∀ p ∈ U, FiniteAt π Z p)
    (s : ∀ p ∈ U, ∀ z ∈ Points π Z p, LocalSheet π Z z) :
    IsLocalHomeomorph (onBase π Z U) := by
  have ho := open_projection (Z := Z) (π := π) (U := U) fun _ hy _ hz ↦ (s _ hy _ hz).lifts
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  obtain ⟨G,hG,hz,hi⟩ := (s _ z.property.2 _ ⟨z.property.1,rfl⟩).injective
  let A := (Subtype.val : overSet π Z U → V) ⁻¹' G
  have ha : IsOpen A := hG.preimage continuous_subtypeVal
  refine ⟨A,ha.mem_nhds hz,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(proper_projection h).continuous.comp continuous_subtypeVal,?_,ho.comp ha.isOpenMap_subtypeVal⟩⟩
  intro x y he
  exact Subtype.ext (Subtype.ext (hi ⟨x.val.property.1,x.property⟩ ⟨y.val.property.1,y.property⟩
    (congrArg Subtype.val he)))

theorem projection_cover (h : ∀ p ∈ U, FiniteAt π Z p)
    (s : ∀ p ∈ U, ∀ z ∈ Points π Z p, LocalSheet π Z z) :
    IsCoveringMap (onBase π Z U) :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr
    ((closed_projection h).isCoveringMapOn_of_isLocalHomeomorphOn
      (fun p _ ↦ finite_fibre p (h _ p.property)) (projection_local h s).isLocalHomeomorphOn)

theorem ProjectionData.cover {d : B → ℂ} (P : ProjectionData π Z U d) :
    IsCoveringMap (onBase π Z (away U d)) :=
  projection_cover (fun p hp ↦ P.finite p hp.1) P.sheet

end ANNS.ChapterIII.Parametrization
