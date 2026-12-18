module

public import Oka.TraceRestrictionLinear

/-! Joint detection by the actual fibre restrictions modulo the kernel of the Leray edge. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRestriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase LerayBoundary
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable [T2Space X] (h : ProperSupport f M)

include c h in
theorem joint (q : ℕ) (x y : (under M).H q) :
    (∀ p, restrict f p M q x = restrict f p M q y) ↔ edge σ M q x = edge σ M q y := by
  constructor
  · intro r
    apply Godement.injective c (im σ M q) ⊤
    apply (Godement.sections c (im σ M q) ⊤).injective
    funext p
    exact ((inverse σ c p.val M h q x).symm.trans
      ((congrArg (SupportTrace.equiv σ c p.val M h q).symm (r p.val)).trans
        (inverse σ c p.val M h q y)))
  intro a p
  rw [← comparison σ c p M h,← comparison σ c p M h,atPoint_apply,atPoint_apply,a]

theorem range (q : ℕ) (k : Function.Surjective (Leray.edge σ M q))
    (v : ∀ p, target f p M q) :
    (∃ x, ∀ p, restrict f p M q x = v p) ↔
      ∃ s : Sec (im σ M q) ⊤, ∀ p, SupportTrace.equiv σ c p M h q
        (germ c (im σ M q) (show p ∈ (⊤ : Opens Y) from trivial) s) = v p := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨edge σ M q x,fun p => (comparison σ c p M h q x).trans (hx p)⟩
  rintro ⟨s,hs⟩
  obtain ⟨x,hx⟩ := k (normalize q s)
  refine ⟨x,fun p => ?_⟩
  rw [← comparison σ c p M h q,atPoint_apply,edge_apply,hx,normalize_sq,hs]
end Oka.Grauert.TraceRestriction
