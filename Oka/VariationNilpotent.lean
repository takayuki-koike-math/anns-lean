module

public import Oka.FlatnessSmall

/-! A germ is nilpotent precisely when the underlying function vanishes in a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence Flatness
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (x : X)

theorem nil_iff (D : Thickening S B) {p : Y} {V : Opens Y} (h : p ∈ V)
    (v : Coeff S V) :
    IsNilpotent (StalkRing.germ S h v) ↔
      ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ V, StalkRing.eval D y (StalkRing.germ S hy v) = 0 := by
  constructor
  · rintro ⟨k,e⟩
    rw [← map_pow] at e
    obtain ⟨W,hw,i,hi⟩ := StalkRing.vanishes e
    filter_upwards [W.isOpen.mem_nhds hw] with y hy _
    apply isNilpotent_iff_eq_zero.mp
    exact ⟨k,by rw [← map_pow,← map_pow,← StalkRing.restrict S i hy,hi,map_zero,map_zero]⟩
  · intro he
    obtain ⟨W,m,o,w⟩ := mem_nhds_iff.mp (he.and (V.isOpen.mem_nhds h))
    let U : Opens Y := ⟨W,o⟩
    have i : U ≤ V := fun _ hu => (m hu).2
    have z : ρ B.R i (D.map V v) = 0 := by
      apply B.ext
      intro y
      rw [map_zero,B.res]
      have l := (m y.property).1 (i y.property)
      rw [eval_germ] at l
      exact l
    apply StalkRing.kernel_nil D p
    rw [RingHom.mem_ker,reduce_germ,← StalkRing.restrict B.R i w,z,map_zero]
end Oka.Grauert.Variation
