module

public import Oka.SupportBoundaryKernel

/-! Compatibility of proper base change on the support with all connecting homomorphisms, without an injective preserving support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact) (k : ProperSupport f C.X₂)
variable [T2Space X]

theorem boundary_formula (q : ℕ) (x : source σ c p C.X₃ q) :
    equiv σ c p C.X₁ (first e k) (q+1) (boundary σ c p e q x) =
    fibreBoundary f p e q (equiv σ c p C.X₃ (last e k) q x) := by
  let a := intoLarger σ c e
  let b := fromRow σ c C
  have t := larger_exact σ c e
  have m := larger_middle σ c k
  have r : ProperSupport f (row σ c C.X₁).X₂ :=
    Godement.proper_middle (scalars σ c) (first e k)
  obtain ⟨y,hy⟩ := row_onto σ c p C.X₁ q (boundary σ c p e q x)
  have z : boundary σ c p t q (leftMap σ c p b.τ₃ q y) =
      boundary σ c p t q (leftMap σ c p a.τ₃ q x) := by
    refine (boundary_natural σ c p (row_exact σ c C.X₁) t q b y).symm.trans ?_
    refine Eq.trans ?_ (boundary_natural σ c p e t q a x)
    exact congrArg (leftMap σ c p (𝟙 C.X₁) (q+1)) hy
  have eq := (boundary_eq σ c p t m q _ _).mp z
  have A := through_row σ c p e k t m a q x
  have B := through_row σ c p (row_exact σ c C.X₁) r t m b q y
  rw [← hy,row_formula]
  refine (right_id p C.X₁ (f := f) (q+1) _).symm.trans ?_
  refine B.symm.trans (eq.trans (A.trans ?_))
  exact right_id p C.X₁ (f := f) (q+1) _
end Oka.Grauert.SupportTrace
