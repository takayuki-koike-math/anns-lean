module

public import Oka.NormalizeTest

/-! Coordinate values of a section and recovery from the image filter. -/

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

theorem near_test (hj : Tendsto j F (𝓝[E] p)) (hp : p ∈ U) :
    ∀ᶠ y in F, j y ∈ U :=
  (hj.mono_right nhdsWithin_le_nhds).eventually (U.isOpen.eventually_mem hp)

/-- Pull a representative back to a coordinate filter. -/
def Test.coord (d : Test S E) (hj : Tendsto j F (𝓝[E] p)) (hp : p ∈ U) :
    Coeff S U →+* Germ F ℂ where
  toFun s := d.fn U s ∘ j
  map_one' := by
    apply Germ.coe_eq.mpr
    filter_upwards [near_test hj hp] with y hy
    exact (d.app _ ⟨j y,hy⟩).trans (map_one _)
  map_zero' := by
    apply Germ.coe_eq.mpr
    filter_upwards [near_test hj hp] with y hy
    exact (d.app _ ⟨j y,hy⟩).trans (map_zero _)
  map_add' s t := by
    apply Germ.coe_eq.mpr
    filter_upwards [near_test hj hp] with y hy
    let x : U := ⟨j y,hy⟩
    exact (d.app _ x).trans ((map_add _ s t).trans (congrArg₂ (· + ·)
      (d.app s x).symm (d.app t x).symm))
  map_mul' s t := by
    apply Germ.coe_eq.mpr
    filter_upwards [near_test hj hp] with y hy
    let x : U := ⟨j y,hy⟩
    exact (d.app _ x).trans ((map_mul _ s t).trans (congrArg₂ (· * ·)
      (d.app s x).symm (d.app t x).symm))

theorem Test.coord_eq (d : Test S E) (hj : Tendsto j F (𝓝[E] p))
    (hk : Tendsto k (𝓝[E] p) F) (e : j ∘ k =ᶠ[𝓝[E] p] id)
    {hp : p ∈ U} {s t : Coeff S U} (he : d.coord hj hp s = d.coord hj hp t) :
    d.fn U s =ᶠ[𝓝[E] p] d.fn U t := by
  have h : (d.fn U s ∘ j) =ᶠ[F] d.fn U t ∘ j := Germ.coe_eq.mp he
  filter_upwards [hk.eventually h,e] with x hx ex
  change j (k x) = x at ex
  change d.fn U s (j (k x)) = d.fn U t (j (k x)) at hx
  rwa [ex] at hx
end Oka.Grauert.Normalize
