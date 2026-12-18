module

public import Oka.ProductGermSlices

/-! Membership in an extended ideal implies membership after vertical restriction at all nearby points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

theorem vertical {s : P a b x y} (h : Rep (product a b) s H) :
    ∀ᶠ z in 𝓝 x, ∃ t : baseStalk B y, Rep B t (fun w => H (z,w)) := by
  have l : Continuous (fun z : X => (z,y)) := continuous_id.prodMk continuous_const
  filter_upwards [(l.tendsto x).eventually h.hol.near] with z hz
  obtain ⟨r,hr⟩ := of_hol hz
  exact ⟨_,rep_atLeft a b hr⟩

def Restricts (x : X) (L : Ideal (baseStalk B y)) (s : P a b x y) : Prop :=
  ∃ H : X × Y → ℂ, Rep (product a b) s H ∧
    ∀ᶠ z in 𝓝 x, ∃ t ∈ L, Rep B t (fun w => H (z,w))

theorem restricts (L : Ideal (baseStalk B y)) {s : P a b x y}
    (hs : s ∈ L.map (snd a b x y)) : Restricts a b x L s := by
  change s ∈ Submodule.span (P a b x y) (snd a b x y '' (L : Set (baseStalk B y))) at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨t,ht,rfl⟩ := hs
    obtain ⟨g,hg⟩ := represents t
    exact ⟨_,rep_snd a b x hg,Eventually.of_forall fun _ => ⟨_,ht,hg⟩⟩
  | zero => exact ⟨0,rep_zero,Eventually.of_forall fun _ => ⟨0,L.zero_mem,rep_zero⟩⟩
  | add s t _ _ l m =>
    obtain ⟨F,hF,e⟩ := l
    obtain ⟨G,hG,d⟩ := m
    refine ⟨_,hF.add hG,?_⟩
    filter_upwards [e,d] with z hz wz
    obtain ⟨p,hp,t⟩ := hz
    obtain ⟨q,hq,r⟩ := wz
    exact ⟨_,L.add_mem hp hq,t.add r⟩
  | smul s t _ l =>
    obtain ⟨F,hF,e⟩ := l
    obtain ⟨G,hG⟩ := represents s
    refine ⟨_,hG.mul hF,?_⟩
    filter_upwards [e,vertical a b hG] with z hz wz
    obtain ⟨p,hp,t⟩ := hz
    obtain ⟨q,r⟩ := wz
    exact ⟨_,Ideal.mul_mem_left L q hp,r.mul t⟩

theorem vertical_mem (L : Ideal (baseStalk B y)) {s : P a b x y}
    (hs : s ∈ L.map (snd a b x y)) (h : Rep (product a b) s H) :
    ∀ᶠ z in 𝓝 x, ∃ t ∈ L, Rep B t (fun w => H (z,w)) := by
  obtain ⟨F,hF,e⟩ := restricts a b L hs
  have d := hF.eq h
  obtain ⟨U,hU,V,hV,k⟩ := mem_nhds_prod_iff.mp d
  filter_upwards [e,hU] with z hz l
  obtain ⟨t,ht,q⟩ := hz
  exact ⟨t,ht,q.congr (Eventually.mono hV fun _ w => k ⟨l,w⟩)⟩
end Oka.Grauert.ProductGerm
