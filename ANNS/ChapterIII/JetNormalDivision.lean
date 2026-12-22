module

public import ANNS.ChapterIII.JetPatches

/-! # ANNS V.4.8. Division by the normal coordinate along all overlaps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
namespace Patches

theorem often_ne (hx : x ∈ (P.frame i).domain) : ∃ᶠ y in 𝓝 x, P.w i y ≠ 0 := by
  by_cases he : P.w i x = 0
  · let e := (P.frame i).e
    obtain ⟨u,hu⟩ := Slice.surjective n 1 (fun _ => 1)
    let v := fun t : ℂ => e x + t • u
    have hv : Tendsto v (𝓝[≠] 0) (𝓝 (e x)) := by
      have hc : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
      have hh : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) := hc.continuousAt.continuousWithinAt
      simpa only [v,zero_smul,add_zero] using hh
    intro h
    have h₁ := (e.tendsto_symm hx).comp hv
    have h₂ := hv.eventually (e.open_target.eventually_mem (e.map_source hx))
    have hn : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t,ht,hv',ht'⟩ := (hn.and (h₂.and (h₁.eventually h))).exists
    apply ht
    have hzero : P.w i (e.symm (v t)) = 0 := not_ne_iff.mp ht'
    change Slice.last n 1 (e (e.symm (v t))) 0 = 0 at hzero
    rw [e.right_inv hv'] at hzero
    change Slice.last n 1 (e x) 0 = 0 at he
    simpa only [v,map_add,map_smul,Pi.add_apply,Pi.smul_apply,he,hu,smul_eq_mul,
      zero_add,mul_one] using hzero
  · exact fun h => h.self_of_nhds he

theorem cancel (hx : x ∈ (P.frame i).domain) {f g : X → ℂ}
    (hf : A.Good f x) (hg : A.Good g x)
    (he : ∀ᶠ y in 𝓝 x, P.w i y * f y = P.w i y * g y) : f x = g x := by
  by_contra h
  have hn := (hf.continuousAt.tendsto.prodMk_nhds hg.continuousAt.tendsto).eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem
      (show (f x,g x) ∈ {v : ℂ × ℂ | v.1 ≠ v.2} from h))
  exact P.often_ne hx ((he.and hn).mono fun _ t hne => t.2 (mul_left_cancel₀ hne t.1))

def quotient (i : J) (f : X → ℂ) (x : X) : ℂ :=
  if h : ∃ g : X → ℂ, A.Good g x ∧ ∀ᶠ y in 𝓝 x, f y = P.w i y * g y
  then h.choose x else 0

theorem quotient_matches {f g : X → ℂ} (hx : x ∈ (P.frame i).domain)
    (hg : A.Good g x) (he : ∀ᶠ y in 𝓝 x, f y = P.w i y * g y) :
    P.quotient i f x = g x := by
  have h : ∃ g : X → ℂ, A.Good g x ∧ ∀ᶠ y in 𝓝 x, f y = P.w i y * g y := ⟨g,hg,he⟩
  rw [quotient,dite_eq_left h]
  exact P.cancel hx h.choose_spec.1 hg ((h.choose_spec.2.and he).mono fun _ e => e.1.symm.trans e.2)

theorem quotient_spec {f : X → ℂ} (hi : z ∈ P.U i) (hf : A.Good f z.val)
    (he : ∀ᶠ u in 𝓝 z, f u.val = 0) :
    A.Good (P.quotient i f) z.val ∧
    ∀ᶠ y in 𝓝 z.val, f y = P.w i y * P.quotient i f y := by
  have hx : z.val ∈ (P.frame i).domain := P.inside i hi
  have hS : ∀ᶠ y in 𝓝 z.val, y ∈ S → f y = 0 := by
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at he
    exact he.mono fun y hy h => hy ⟨y,h⟩ rfl
  obtain ⟨c,hc⟩ := (P.frame i).divide hx hf hS
  have ht : ∀ᶠ y in 𝓝 z.val, f y = P.w i y * c 0 y := by
    filter_upwards [hc] with y hy
    rw [hy.2,Fin.sum_univ_one,mul_comm]
    rfl
  have eq : c 0 =ᶠ[𝓝 z.val] P.quotient i f := by
    filter_upwards [hc,(P.frame i).domain.isOpen.eventually_mem hx,ht.eventually_nhds]
      with y hy hw hh
    exact (P.quotient_matches hw (hy.1 0) hh).symm
  exact ⟨(hc.self_of_nhds.1 0).congr eq,(ht.and eq).mono fun y h => by rw [h.1,h.2]⟩

end Patches

end ANNS.ChapterIII.NormalJet
