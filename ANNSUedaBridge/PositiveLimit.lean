module

public import ANNSUedaBridge.ZeroLimit

/-! # ANNS IV.1.44. The asymptotically positive non-torsion case, formula (280). -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 604000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

variable [Countable P.I] (v : BaseBasis P l)

def liftBase : BaseOne B →ₗ[ℂ] Germ P :=
  (germ P 0).comp (pullBase P l (stageDisc 0))

omit [Countable P.I] in
theorem liftBase_stage (i : ℕ) (x : BaseOne B) :
    liftBase P l x = germ P i (pullBase P l (stageDisc i) x) := by
  change germ P 0 (pullBase P l (stageDisc 0) x) = _
  rw [← move P (Nat.zero_le i),pull_restrict]

theorem left_inv (x : BaseOne B) :
    zeroTerm P u h p l (liftBase P l x) = x := by
  rw [liftBase_stage P l 0,zeroTerm_germ,term_pull]

include v h in
theorem liftBase_continuous [Nonempty X] : Continuous (liftBase P l) := by
  let _ := oneTopology P (stageDisc 0)
  exact (continuous P 0).comp (pull_continuous P h (radial 0) l v)

variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
    (hn : ¬ IsOfFinAddOrder (line P)) (hp : 0 < alpha P h)

include k hn hp in
theorem right_inv (x : Germ P) :
    liftBase P l (zeroTerm P u h p l x) = x := by
  obtain ⟨i,y,rfl⟩ := generate P x
  obtain ⟨j,w,H⟩ := inside hp i
  rw [zeroTerm_germ,liftBase_stage P l j,← shrink_pull P u h (radial i) p l k hn (radial j) H]
  exact move P w y

/-- The isomorphism in (280); its inverse is coefficient extraction,
even when no fixed disc has Hausdorff cohomology. -/
def formula_280 (k : Elliptic.CanonicalZero b) (hn : ¬ IsOfFinAddOrder (line P))
    (hp : 0 < alpha P h) : BaseOne B ≃L[ℂ] Germ P where
  toLinearMap := liftBase P l
  invFun := zeroTerm P u h p l
  left_inv := left_inv P u h p l
  right_inv := right_inv P u h p l k hn hp
  continuous_toFun := liftBase_continuous P h l (base_basis P l k).some
  continuous_invFun := zeroTerm_continuous P u h p l (base_basis P l k).some

include hp in
theorem formula_280_apply (i : ℕ) (x : BaseOne B) :
    formula_280 P u h p l k hn hp x = germ P i (pullBase P l (stageDisc i) x) :=
  liftBase_stage P l i x

theorem formula_280_symm (i : ℕ) (x : HOne P (stageDisc i)) :
    (formula_280 P u h p l k hn hp).symm (germ P i x) =
      constantTerm P u h (radial i) p l x :=
  zeroTerm_germ P u h p l i x

end LinearTube
end
end ANNS.ChapterIV.JetTopology
