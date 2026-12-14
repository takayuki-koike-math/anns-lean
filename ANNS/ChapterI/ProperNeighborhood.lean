module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic

/-! # I.8.7. Properness promotes local data on a whole fiber to saturated neighborhoods. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology


namespace ANNS.Ehresmann

variable {M N Y : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
    {f : M → N} {q : N}

theorem saturate (hp : IsProperMap f) {P : M → Prop} (h : ∀ x,f x=q → ∀ᶠ y in 𝓝 x,P y) :
    ∀ᶠ u in 𝓝 q,∀ x,f x=u → P x := by
  let U := interior {x | P x}
  have hq : q ∉ f '' Uᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (h x he))
  filter_upwards [(hp.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hq]
    with u hu x hx
  have hx' : x ∈ U := not_not.mp fun hn ↦ hu ⟨x,hn,hx⟩
  exact interior_subset hx'

omit [TopologicalSpace N] in
theorem near_diagonal [T2Space Y] (p : M → Y)
    (hc : ∀ x,f x=q → ContinuousAt p x)
    (hl : ∀ x,f x=q → ∃ W ∈ 𝓝 x,InjOn p W) (hi : InjOn p (f ⁻¹' {q}))
    (x : M × M) (hx : Prod.map f f x=(q,q)) :
    ∀ᶠ y in 𝓝 x,p y.1=p y.2 → y.1=y.2 := by
  have h₁ : f x.1=q := congrArg Prod.fst hx
  have h₂ : f x.2=q := congrArg Prod.snd hx
  by_cases he : p x.1=p x.2
  · obtain ⟨W,hW,hiW⟩ := hl _ h₁
    have hw : W ∈ 𝓝 x.2 := (hi (show x.1 ∈ f ⁻¹' {q} from h₁) h₂ he) ▸ hW
    filter_upwards [(continuous_fst.continuousAt (x:=x)).preimage_mem_nhds hW,
      (continuous_snd.continuousAt (x:=x)).preimage_mem_nhds hw] with y hy hy'
    exact fun e ↦ hiW hy hy' e
  have ha : ContinuousAt (p ∘ Prod.fst) x := (hc _ h₁).comp continuous_fst.continuousAt
  have hb : ContinuousAt (p ∘ Prod.snd) x := (hc _ h₂).comp continuous_snd.continuousAt
  obtain ⟨A,B,hA,hB,haA,hbB,hd⟩ := t2_separation he
  filter_upwards [ha.preimage_mem_nhds (hA.mem_nhds haA),hb.preimage_mem_nhds (hB.mem_nhds hbB)] with y hy hz
  intro e
  exact (Set.disjoint_left.mp hd hy (show p y.1 ∈ B from e.symm ▸ (show p y.2 ∈ B from hz))).elim

theorem over_injective [T2Space Y] (hp : IsProperMap f) (p : M → Y)
    (hc : ∀ x,f x=q → ContinuousAt p x)
    (hl : ∀ x,f x=q → ∃ W ∈ 𝓝 x,InjOn p W) (hi : InjOn p (f ⁻¹' {q})) :
    ∃ V ∈ 𝓝 q, InjOn p (f ⁻¹' V) := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_prod_iff.mp (show
    {u | ∀ x,Prod.map f f x=u → p x.1=p x.2 → x.1=x.2} ∈ (𝓝 q) ×ˢ (𝓝 q) from by
      rw [← nhds_prod_eq]
      exact saturate (hp.prodMap hp) (near_diagonal p hc hl hi))
  exact ⟨_,inter_mem hU hW,fun x hx y hy ↦ h (show (f x,f y) ∈ U ×ˢ W from
    ⟨hx.1,hy.2⟩) (x,y) rfl⟩

end ANNS.Ehresmann
