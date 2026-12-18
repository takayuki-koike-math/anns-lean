module

public import Oka.SaturationTail
public import Oka.LerayFiniteness
public import Oka.ConvexCompact

/-! On infinite support there is a proper countably generated module indistinguishable from all sections by finite jet tests. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))

variable (d : Remmert.Isolated E)

include b H hM

include d in
theorem tail_dense : saturate (tail D c M E) = ⊤ := by
  apply eq_top_iff.mpr
  intro s _
  apply (mem D c _ b hM _).mpr
  intro p
  obtain ⟨k,e⟩ := jet_order D c (tail D c M E) b hM s p
  let n (y : (insert p E : Set Y)) : ℕ := if y.val = p then k else 1
  let v (y : (insert p E : Set Y)) := if y.val = p then atPoint c M y.val s else 0
  obtain ⟨t,ht⟩ := jets D c b hM H (add_point d p) n v
  have h : t ∈ tail D c M E := by
    have ne : ∀ᶠ y : E in cofinite, y.val ≠ p := by
      by_cases hp : p ∈ E
      · filter_upwards [eventually_cofinite_ne (⟨p,hp⟩ : E)] with y hy
        exact fun eq => hy (Subtype.ext eq)
      exact Eventually.of_forall fun y e => hp (e ▸ y.property)
    change ∀ᶠ y : E in cofinite, atPoint c M y.val t ∈ power D c M y.val 1
    filter_upwards [ne] with y hy
    simpa [n,v,hy] using ht ⟨y.val,Or.inr y.property⟩
  exact e t (by simpa [n,v] using ht ⟨p,Or.inl rfl⟩) (element c _ h p)

include D c in
theorem proper_dense (hi : (moduleSupport M).Infinite) :
    ∃ P : Submodule (Coeff S ⊤) (Sec M ⊤),
      CountablyGenerated P ∧ P ≠ ⊤ ∧ saturate P = ⊤ := by
  have hn : ¬ IsCompact (moduleSupport M) := fun e =>
    hi (Convexity.finite_compact b H e (support_analytic_thickening D b hM))
  obtain ⟨E,i,h,l,k⟩ := Leray.infinite_discrete (support_closed M) hn
  have : Infinite E := infinite_coe_iff.mpr k
  have d := Leray.isolated_of h l
  obtain ⟨Q,j,t,e⟩ := dense_countable D c (tail D c M E) b hM
  exact ⟨Q,t,fun he => tail_proper D c b hM H d i (eq_top_iff.mpr (he.ge.trans j)),
    e.trans (tail_dense D c b H hM d)⟩
end Oka.Grauert.Saturation
