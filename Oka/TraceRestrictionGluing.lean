module

public import Oka.TraceRestrictionJoint

/-! A family of fibre cohomology classes is globally realizable exactly when locally given by sections of the higher direct image, provided the Leray edge is onto. -/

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

def Representable (q : ℕ) (v : ∀ p, target f p M q) : Prop :=
  ∀ p : Y, ∃ U : Opens Y, p ∈ U ∧ ∃ s : Sec (im σ M q) U, ∀ y : U,
    SupportTrace.equiv σ c y.val M h q (germ c (im σ M q) y.property s) = v y.val

theorem realizes (q : ℕ) (k : Function.Surjective (Leray.edge σ M q))
    (v : ∀ p, target f p M q) :
    (∃ x, ∀ p, restrict f p M q x = v p) ↔ Representable σ c M h q v := by
  rw [range σ c M h q k v]
  constructor
  · rintro ⟨s,hs⟩ p
    exact ⟨⊤,trivial,s,fun y => hs y.val⟩
  intro t
  let w (p : (⊤ : Opens Y)) := (SupportTrace.equiv σ c p.val M h q).symm (v p.val)
  have r : ∀ p : (⊤ : Opens Y), ∃ (U : Opens Y) (i : U ≤ ⊤), p.val ∈ U ∧
      ∃ s : Sec (im σ M q) U, ∀ y : U,
        germ c (im σ M q) y.property s = w ⟨y.val,i y.property⟩ := by
    intro p
    obtain ⟨U,hu,s,hs⟩ := t p.val
    refine ⟨U,le_top,hu,s,fun y => ?_⟩
    exact (SupportTrace.equiv σ c y.val M h q).eq_symm_apply.mpr (hs y)
  obtain ⟨s,hs,_⟩ := Restriction.glue c w r
  exact ⟨s,fun p => (SupportTrace.equiv σ c p M h q).eq_symm_apply.mp (hs ⟨p,trivial⟩)⟩

include c h in
theorem detect (q : ℕ) (k : Function.Injective (Leray.edge σ M q))
    (x y : (under M).H q) :
    x = y ↔ ∀ p, restrict f p M q x = restrict f p M q y := by
  rw [joint σ c M h]
  exact ((show Function.Injective (edge σ M q) from
    (Function.Involutive.injective (normalize_sq (A := Sec (im σ M q) ⊤) q)).comp k).eq_iff).symm
end Oka.Grauert.TraceRestriction
