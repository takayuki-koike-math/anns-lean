module

public import ANNS.ChapterIII.FiberBaseCoordinate
public import ANNS.ChapterIII.FiberCoefficientClass

/-! # ANNS III.2.209. Untwisting a Laurent coefficient in every degree where the transitions become one. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2260000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
open ComplexGeometry.AnalyticGeometry
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (S : IsComplexSpace B.object) {i j : I} {m : ℕ}
variable (r : Radial A) (q : Radial D)

def Untwisted (a : Edges U Torus) (n : ℤ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → transition a i j x ^ (-n) = 1

theorem untwisted_zero (a : Edges U Torus) : Untwisted a 0 := by
  intro i j x _ _
  rw [neg_zero,zpow_zero]

theorem untwisted_period (t : Normalized a m) (d : (m : ℤ) ∣ n) : Untwisted a n :=
  t.power (dvd_neg.mpr d)

variable (f : Cocycle B a A F₁) (e : Untwisted a n)

def pairCochain (h : Pairwise B U A F₁) (r : Radial A) (n : ℤ) : Scalar.cochains B S U 1 :=
  Scalar.edges B S (U := U) fun i j =>
    Scalar.make B S _ (coefficients A F₁ n i j) fun x hx =>
      h.twist r n i j x hx.1 hx.2

theorem pair_value (h : Pairwise B U A F₁) (n : ℤ) (hi : x ∈ U i) (hj : x ∈ U j) :
    Scalar.value B S (Scalar.double B S (pairCochain S h r n) i j) ⟨x,hi,hj⟩ =
      coefficients A F₁ n i j x := by
  unfold pairCochain
  rw [Scalar.edges_apply]
  rfl

include e in
theorem closed_degree (h : Cocycle B a A F₁) :
    Scalar.differential B S U 1 (pairCochain S h.hol r n) = 0 := by
  apply Scalar.closed
  intro i j k x hi hj hk
  rw [pair_value S r _ n hj hk,pair_value S r _ n hi hk,pair_value S r _ n hi hj]
  have p := h.signed r n i j k x hi hj hk
  rwa [e i j x hi hj,one_mul] at p

def degree (f : Cocycle B a A F₁) (e : Untwisted a n) : Scalar.cycles B S U :=
  Scalar.cycle B S _ (closed_degree S r e f)

theorem degree_value (hi : x ∈ U i) (hj : x ∈ U j) :
    Scalar.entry B S (degree S r f e) i j x = coefficients A F₁ n i j x := by
  rw [Scalar.entry_eq B S _ hi hj]
  exact pair_value S r f.hol n hi hj

theorem degree_natural (d : D ≤ A) :
    degree S q (f.restrict d) e = degree S r f e := by
  apply Scalar.ext_cycle
  intro i j x hi hj
  rw [degree_value S q _ e hi hj,degree_value S r f e hi hj]
  exact f.hol.natural r q d n i j x hi hj

end ANNS.ChapterIII.FiberExpansion.Overlap
