module

public import Oka.NormalizeTestCoordinate

/-! A stalk isomorphism specified on every germ by coordinate values. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

variable {L : Type} {F : Filter L} {j : L → X} {k : X → L}

theorem Test.equiv (d : Test S E) (hj : Tendsto j F (𝓝[E] p))
    (hk : Tendsto k (𝓝[E] p) F) (e : j ∘ k =ᶠ[𝓝[E] p] id)
    (r : R →+* Germ F ℂ) (hi : Function.Injective r)
    (rep : ∀ (U : Opens X) (hp : p ∈ U) (s : Coeff S U), ∃ a, r a = d.coord hj hp s)
    (lift : ∀ a, ∃ (U : Opens X) (hp : p ∈ U) (s : Coeff S U), r a = d.coord hj hp s) :
    ∃ c : stalk S p ≃+* R, ∀ (U : Opens X) (hp : p ∈ U) (s : Coeff S U),
      r (c (germ S hp s)) = d.coord hj hp s := by
  choose φ hφ using rep
  suffices H : ∃ c : stalk S p ≃+* R, ∀ (U : Opens X) (hp : p ∈ U) (s : Coeff S U),
      c (germ S hp s) = φ U hp s by
    obtain ⟨c,hc⟩ := H
    exact ⟨c,fun U hp s => (congrArg r (hc U hp s)).trans (hφ U hp s)⟩
  apply StalkModel.equiv (StalkRing.presheaf S) p φ
  · intro U D i h s
    apply hi
    rw [hφ,hφ]
    apply Germ.coe_eq.mpr
    filter_upwards [near_test hj h] with x hx using d.res i.le s _ hx
  · intro U h s t he
    have v := (hφ U h s).symm.trans ((congrArg r he).trans (hφ U h t))
    obtain ⟨D,hd,i,ht⟩ := d.shrink h (d.coord_eq hj hk e v)
    exact ⟨D,hd,homOfLE i,ht⟩
  · intro a
    obtain ⟨U,hp,s,h⟩ := lift a
    exact ⟨U,hp,s,hi ((hφ U hp s).trans h.symm)⟩
  · intro U h s t
    apply hi
    rw [hφ,map_add,map_add,hφ,hφ]
  · intro U h s t
    apply hi
    rw [hφ,map_mul,map_mul,hφ,hφ]
end Oka.Grauert.Normalize
