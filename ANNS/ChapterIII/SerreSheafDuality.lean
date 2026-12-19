module

public import ANNS.ChapterIII.SerreSheafCoefficients
public import ANNS.ChapterIII.SerreCanonical

/-! # ANNS III.2.121. Continuous duality for II.3.61 induced by integration, with arbitrary bundle presentation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M N : Coefficients A} (b : A.Pure n)
variable {E : Object A r} (e : M ≅ E.sheaf)

variable [T2Space X] [CompactSpace X]
variable {b} (g : Fundamental.Metric b)
open Partners

def Group.upgrade (a : Group A M q ≃ₗ[ℂ] Module.Dual ℂ (Group A N l))
    (hf : FiniteDimensional ℂ (Group A M q)) (hg : FiniteDimensional ℂ (Group A N l)) :
    Group A M q ≃L[ℂ] StrongDual ℂ (Group A N l) :=
  (a.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

omit [T2Space X] [CompactSpace X] in
@[simp] theorem Group.upgrade_apply (a : Group A M q ≃ₗ[ℂ] Module.Dual ℂ (Group A N l))
    (hf : FiniteDimensional ℂ (Group A M q)) (hg : FiniteDimensional ℂ (Group A N l))
    (x : Group A M q) (y : Group A N l) :
    Group.upgrade a hf hg x y = a x y := rfl

def induced (hq : q + l = n) :
    Group A M q ≃L[ℂ] StrongDual ℂ (Group A (twist b M) l) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let a := (evaluation E.data).dolIso g (Nat.zero_add n) hq
  exact Group.upgrade (((ordinary b e q).symm.trans a).trans (twisted b e l).symm.dualMap)
    (finite_pair b e q l).1 (finite_pair b e q l).2

theorem induced_metric (G : Fundamental.Metric b) (hq : q+l = n) :
    induced e g hq = induced e G hq := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  unfold induced
  dsimp only
  rw [(evaluation E.data).dolIso_independent g G]

end Serre

end ANNS.ChapterIII.ComplexGeometry
