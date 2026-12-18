module

public import Oka.ProductGermRestriction

/-! A relation of product germs modulo any extended ideal yields a vector of scalar relations on the second factor. -/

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

theorem contract (L : Ideal (baseStalk B y)) (x : X) :
    (L.map (snd a b x y)).comap (snd a b x y) = L := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro s hs
  obtain ⟨g,hg⟩ := represents s
  obtain ⟨t,ht,kt⟩ := (vertical_mem a b L hs (rep_snd a b x hg)).self_of_nhds
  exact (kt.unique hg) ▸ ht

theorem relation [Fintype I] (L : Ideal (baseStalk B y))
    {s : I → baseStalk A x} (t : I → baseStalk B y) {F : I → X → ℂ}
    (hs : ∀ i, Rep A (s i) (F i))
    (h : ∑ i, fst a b x y (s i) * snd a b x y (t i) ∈ L.map (snd a b x y)) :
    ∀ᶠ z in 𝓝 x, ∑ i, scalar b y (F i z) * t i ∈ L := by
  choose G hG using fun i => represents (t i)
  have e := vertical_mem a b L h (rep_sum Finset.univ fun i _ =>
    (rep_fst a b y (hs i)).mul (rep_snd a b x (hG i)))
  filter_upwards [e] with z hz
  obtain ⟨q,hq,m⟩ := hz
  have d : q = ∑ i, scalar b y (F i z) * t i :=
    m.unique (rep_sum Finset.univ fun i _ => (rep_const b _).mul (hG i))
  exact d ▸ hq
end Oka.Grauert.ProductGerm
