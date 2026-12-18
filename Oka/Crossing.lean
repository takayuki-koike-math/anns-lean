module

public import Oka.Punctured

/-! The union of two coordinate subspaces meeting at the origin, including unequal dimensions. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Crossing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
open Third Second FiniteMap HolGerm

def axes (E F : Type) [Zero E] [Zero F] : Set (E × F) := {z | z.2 = 0 ∨ z.1 = 0}
def arms (E F : Type) [Zero E] [Zero F] := axes E F \ {0}
variable (E F)

theorem analytic (p : E × F) : AnalyticSetAt (axes E F) p :=
  image_union (vector_zero analyticAt_snd) (vector_zero analyticAt_fst)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem left_smooth (x : E) (hx : x ≠ 0) : (x, (0 : F)) ∈ smooth (axes E F) := by
  refine ⟨Or.inl rfl, fun z => (z.1,0),analyticAt_fst.prod analyticAt_const,?_⟩
  filter_upwards [continuousAt_fst.eventually_ne (x := (x,(0 : F))) hx] with z hz
  exact ⟨Or.inl rfl,fun h => Prod.ext rfl (Or.resolve_right h hz).symm⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem right_smooth (y : F) (hy : y ≠ 0) : ((0 : E),y) ∈ smooth (axes E F) := by
  refine ⟨Or.inr rfl,fun z => (0,z.2),analyticAt_const.prod analyticAt_snd,?_⟩
  filter_upwards [continuousAt_snd.eventually_ne (x := ((0 : E),y)) hy] with z hz
  exact ⟨Or.inr rfl,fun h => Prod.ext (Or.resolve_left h hz).symm rfl⟩

variable [Nontrivial E] [Nontrivial F]

omit [Nontrivial F] in
theorem dense : DensePart (arms E F) (axes E F) 0 := by
  refine ⟨Eventually.of_forall ?_,Eventually.of_forall ?_,?_⟩
  · rintro ⟨x,y⟩ ⟨(hy|hx),hn⟩
    · change y = 0 at hy
      subst y
      exact left_smooth E F x fun h => hn (Prod.ext h rfl)
    · change x = 0 at hx
      subst x
      exact right_smooth E F y fun h => hn (Prod.ext rfl h)
  · intro z hz hn
    by_cases h : z = 0
    · subst z
      have ht : Tendsto (fun x : E => (x,(0 : F))) (𝓝 0) (𝓝 0) :=
        continuousAt_id.prodMk_nhds continuousAt_const
      obtain ⟨x,hx,hx'⟩ := (((ht.eventually hn).filter_mono
        (nhdsWithin_le_nhds (s := {(0 : E)}ᶜ))).and self_mem_nhdsWithin).exists
      exact hx ⟨Or.inl rfl,fun he => hx' (congrArg Prod.fst he)⟩
    exact hn.self_of_nhds ⟨hz,h⟩
  · apply analytic_congr (vector_zero (g := id) analyticAt_id)
    exact Eventually.of_forall fun z => by
      change z = 0 ↔ z ∈ axes E F ∧ ¬(z ∈ axes E F ∧ z ∉ ({0} : Set (E × F)))
      by_cases h : z = 0
      · simp [h,axes]
      · simp [h]

def axisL := axisHom (fun x : E => (x,(0 : F))) rfl
  (fun _ => analyticAt_id.prod analyticAt_const) (left_smooth E F)

def axisR := axisHom (fun y : F => ((0 : E),y)) rfl
  (fun _ => analyticAt_const.prod analyticAt_id) (right_smooth E F)

def branches : WeakLocal (axes E F) 0 →+* HolGerm E × HolGerm F :=
  (axisL E F).prod (axisR E F)

theorem branches_injective : Function.Injective (branches E F) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨f,hf,rfl⟩ := weak_surj a
  have hl := (axis_exists _ rfl (fun _ => analyticAt_id.prod analyticAt_const)
    (left_smooth E F) _).choose_spec f hf rfl
  have hr := (axis_exists _ rfl (fun _ => analyticAt_const.prod analyticAt_id)
    (right_smooth E F) _).choose_spec f hf rfl
  have hg (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] :
      (0 : HolGerm G).representative =ᶠ[𝓝 (0 : G)] (fun _ => 0) :=
    Germ.coe_eq.mp (representative_germ _)
  change ((branches E F (weakClass hf)).1).representative =ᶠ[_] _ at hl
  change ((branches E F (weakClass hf)).2).representative =ᶠ[_] _ at hr
  rw [ha] at hl hr
  have le' := eventually_nhdsWithin_iff.mp (hl.symm.trans ((hg E).filter_mono nhdsWithin_le_nhds))
  have re' := eventually_nhdsWithin_iff.mp (hr.symm.trans ((hg F).filter_mono nhdsWithin_le_nhds))
  apply (weak_eq hf (weak_of_analytic _ (f := fun _ => 0) analyticAt_const)).mpr
  have hd : DenseAlong (arms E F) (smooth (axes E F)) 0 :=
    (dense E F).dense.mono fun _ hz hs => hz hs.1
  apply dense_zero hd (dense E F).sub hf
  filter_upwards [(continuous_fst.tendsto (0 : E × F)).eventually le',
      (continuous_snd.tendsto (0 : E × F)).eventually re']
    with z h1 h2 hz
  rcases hz with ⟨(h|h),hn⟩
  · exact (congrArg f (show z = (z.1,0) from Prod.ext rfl h)).trans
      (h1 (fun hx => hn (Prod.ext hx h)))
  · exact (congrArg f (show z = (0,z.2) from Prod.ext h rfl)).trans
      (h2 (fun hy => hn (Prod.ext h hy)))

theorem branches_surjective : Function.Surjective (branches E F) := by
  rintro ⟨a,b⟩
  let f (z : E × F) := if z.1 = 0 then b.representative z.2 else a.representative z.1
  have ha := a.representative_analytic
  have hb := b.representative_analytic
  have hwa := weak_of_analytic (arms E F) (p := 0) (f := a.representative ∘ Prod.fst)
    (ha.comp_of_eq analyticAt_fst rfl)
  have hwb := weak_of_analytic (arms E F) (p := 0) (f := b.representative ∘ Prod.snd)
    (hb.comp_of_eq analyticAt_snd rfl)
  obtain ⟨A,hA,hf⟩ := hwa
  obtain ⟨B,hB,hg⟩ := hwb
  have hw : WeakGerm (arms E F) 0 f := by
    refine ⟨max A B,le_max_of_le_left hA,?_⟩
    filter_upwards [hf,hg] with z hz hz' hs
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := fun he => hs.2 (Prod.ext hx he)
      obtain ⟨⟨k,hk,he⟩,hn⟩ := hz' hs
      refine ⟨⟨k,hk,?_⟩,by simpa [f,hx] using hn.trans (le_max_right A B)⟩
      filter_upwards [he,continuousAt_snd.eventually_ne hy] with w hew hw hws
      rw [hew hws]
      simp [f,Or.resolve_left hws.1 hw]
    · obtain ⟨⟨k,hk,he⟩,hn⟩ := hz hs
      refine ⟨⟨k,hk,?_⟩,by simpa [f,hx] using hn.trans (le_max_left A B)⟩
      filter_upwards [he,continuousAt_fst.eventually_ne hx] with w hew hw hws
      rw [hew hws]
      simp [f,hw]
  obtain ⟨g,hg,he⟩ := (dense E F).extend hw
  refine ⟨weakClass hg,Prod.ext ?_ ?_⟩
  · refine Eq.trans ?_ (show ofFun _ ha = a from Subtype.ext a.representative_germ)
    apply axis_compute (fun x : E => (x,(0 : F))) rfl
      (fun _ => analyticAt_id.prod analyticAt_const) (left_smooth E F) hg
    have ht : Tendsto (fun x : E => (x,(0 : F))) (𝓝 0) (𝓝 0) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ht.eventually he] with x hx hn
    rw [Function.comp_apply,hx ⟨Or.inl rfl,fun e => hn (congrArg Prod.fst e)⟩]
    exact (ite_eq_right (show x ≠ 0 from hn)).symm
  · refine Eq.trans ?_ (show ofFun _ hb = b from Subtype.ext b.representative_germ)
    apply axis_compute (fun y : F => ((0 : E),y)) rfl
      (fun _ => analyticAt_const.prod analyticAt_id) (right_smooth E F) hg
    have ht : Tendsto (fun y : F => ((0 : E),y)) (𝓝 0) (𝓝 0) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ht.eventually he] with y hy hn
    rw [Function.comp_apply,hy ⟨Or.inr rfl,fun e => hn (congrArg Prod.snd e)⟩]
    simp [f]

def weakEquiv : WeakLocal (axes E F) 0 ≃+* HolGerm E × HolGerm F :=
  RingEquiv.ofBijective (branches E F) ⟨branches_injective E F,branches_surjective E F⟩

/-- In particular this covers two axes, and a line meeting a plane only at the origin. -/
def normalization : Normalization (axes E F) 0 ≃+* HolGerm E × HolGerm F :=
  (normalizationEquiv (analytic E F 0)).symm.toRingEquiv.trans (weakEquiv E F)

local notation "R" => LocalRing (axes E F) 0
local notation "A" => WeakLocal (axes E F) 0

theorem regular_branches {f : E × F → ℂ} (hf : AnalyticAt ℂ f 0) :
    branches E F (algebraMap (R) (A) (residue (axes E F) 0 (germAt f 0 hf))) =
      (ofFun (fun x => f (x,0)) (hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl),
       ofFun (fun y => f (0,y)) (hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)) := by
  rw [scalar_germ]
  exact Prod.ext
    (axis_compute (fun x : E => (x,(0 : F))) rfl
      (fun _ => analyticAt_id.prod analyticAt_const) (left_smooth E F) _
      (hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
      (Eventually.of_forall fun _ => rfl))
    (axis_compute (fun y : F => ((0 : E),y)) rfl
      (fun _ => analyticAt_const.prod analyticAt_id) (right_smooth E F) _
      (hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (Eventually.of_forall fun _ => rfl))

/-- Ordinary functions are the pairs of germs with matching constant terms. -/
theorem regular_iff (u : A) :
    u ∈ Set.range (algebraMap (R) (A)) ↔
      value (branches E F u).1 = value (branches E F u).2 := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨f,hf,rfl⟩ := residue_surj a
    rw [regular_branches E F hf,value_ofFun,value_ofFun]
  · intro he
    let a := (branches E F u).1
    let b := (branches E F u).2
    have he' : a.representative 0 = b.representative 0 :=
      (congrArg Germ.value a.representative_germ).trans
        (he.trans (congrArg Germ.value b.representative_germ.symm))
    let f (z : E × F) := a.representative z.1 + b.representative z.2 - b.representative 0
    have hf : AnalyticAt ℂ f 0 :=
      ((a.representative_analytic.comp_of_eq analyticAt_fst rfl).add
        (b.representative_analytic.comp_of_eq analyticAt_snd rfl)).sub analyticAt_const
    refine ⟨residue _ 0 (germAt f 0 hf),branches_injective E F ?_⟩
    rw [regular_branches E F hf]
    apply Prod.ext
    · apply Subtype.ext
      refine Eq.trans ?_ a.representative_germ
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun x => by simp [f]
    · apply Subtype.ext
      refine Eq.trans ?_ b.representative_germ
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun y => by simp [f,he',add_comm]

theorem nontrivial_idempotent :
    ∃ u : A, u * u = u ∧ u ∉ Set.range (algebraMap (R) (A)) := by
  obtain ⟨u,hu⟩ := branches_surjective E F (1,0)
  refine ⟨u,branches_injective E F (by rw [map_mul,hu]; simp),?_⟩
  rw [regular_iff,hu]
  simp

end Oka.Crossing
