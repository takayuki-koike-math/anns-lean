module

public import Oka.NormalizeIntegralClosure
public import Oka.NormalizeDenominator

/-! Intrinsic criterion for a germ to be a non-zero-divisor via density in a neighbourhood. -/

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

theorem equivalence_nz {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (h : x ∈ nonZeroDivisors R) :
    e x ∈ nonZeroDivisors S := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y hy
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [← map_mul, map_eq_zero_iff _ e.injective] at hy
  rw [mem_nonZeroDivisors_iff_right.mp h z hy,map_zero]

theorem Model.section_dense [FiniteDimensional ℂ V] (m : Model A Z u v p) {hp : p ∈ U} {s : Coeff A.R U}
    (h : germ A.R hp s ∈ nonZeroDivisors (baseStalk A p)) :
    ∀ᶠ x in 𝓝 p, x ∈ closure {y | sectionFn A U s y ≠ 0} := by
  obtain ⟨g,hg,t⟩ := Third.residue_surj (m.baseEquiv (germ A.R hp s))
  have i : (sectionFn A U s ∘ v) =ᶠ[𝓝[Z] (u p)] g := by
    apply Germ.coe_eq.mp
    rw [← m.base_germ hp s,← t,Third.realize_apply Z hg]
  have k := Third.dense_of_nz m.atPoint.analytic hg (by
    rw [t]
    exact equivalence_nz m.baseEquiv h)
  have b : sectionFn A U s =ᶠ[𝓝 p] g ∘ u := by
    filter_upwards [m.forward.eventually i,m] with x hx l
    exact (congrArg (sectionFn A U s) l.left).symm.trans hx
  filter_upwards [m.near,m.atPoint.cont.eventually k.eventually_nhds,b.eventually_nhds] with x n d e
  rw [mem_closure_iff_frequently]
  intro r
  apply mem_closure_iff_frequently.mp (n.dense_nonzero d)
  filter_upwards [e,r] with y hy he z
  exact he fun hz => z (hy.symm.trans hz)

theorem section_dense (a : Atlas A) {hp : p ∈ U} {s : Coeff A.R U}
    (h : germ A.R hp s ∈ nonZeroDivisors (baseStalk A p)) :
    ∀ᶠ x in 𝓝 p, x ∈ closure {y | sectionFn A U s y ≠ 0} := by
  obtain ⟨_,_,_,_,m⟩ := exists_model a p
  exact m.section_dense h
end Oka.Grauert.Normalize
