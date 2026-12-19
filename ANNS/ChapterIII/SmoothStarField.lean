module

public import ANNS.ChapterIII.SmoothStarSymbol

/-! # ANNS III.2.105. Smooth endomorphisms on the existing algebra of local forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}

structure BaseMetric (U : Opens (H n)) where
  m : H n → Mat n
  pos : ∀ x ∈ U,(m x).PosDef
  smooth : ∀ x ∈ U,NormalCoordinates.Smooth m x

theorem SmoothSymbol.smooth (hp : SmoothSymbol P) (g : BaseMetric U)
    (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) : ContDiffOn ℝ ∞ (fun x ↦ d (P (g.m x) v)) U := by
  intro x hx
  have he : SmoothAt g.m x := g.smooth _ hx
  exact ((hp _ (g.pos x hx) v d).comp x he.coord).contDiffWithinAt

theorem SmoothSymbol.lift_exists (hp : SmoothSymbol P) (g : BaseMetric U) :
    ∃ T : Module.End ℂ (Local U),∀ v x,x ∈ U →
      evaluate U x (T v) = P (g.m x) (evaluate U x v) := by
  let f : Local U →ₗ[ℂ] U → Alg n :=
    LinearMap.pi fun x ↦ (P (g.m x)).comp (evaluate U x)
  obtain ⟨T,ht⟩ : ∃ T : Module.End ℂ (Local U),∀ v,∀ x : U,
      (scalarTable U).values n (T v) x = f v x := by
    apply (scalarTable U).realize f
    intro c w
    apply Table.vector
    intro d
    have hs := c.property.1.mul (hp.smooth g w d)
    refine ⟨ofSmooth _ hs,fun x ↦ ?_⟩
    change (ofSmooth _ hs).val x = d (P (g.m x) (evaluate U x _))
    rw [(ofSmooth_eq _ _ x.property).eq_of_nhds,evaluate_basic,map_smul,
      map_smul,smul_eq_mul]
  exact ⟨T,fun v x hx ↦ ht v ⟨x,hx⟩⟩

def operator (g : BaseMetric U) (hp : SmoothSymbol P) : Module.End ℂ (Local U) :=
  (hp.lift_exists g).choose

theorem operator_apply (g : BaseMetric U) (hp : SmoothSymbol P) (v : Local U) (hx : x ∈ U) :
    evaluate U x (operator g hp v) = P (g.m x) (evaluate U x v) :=
  (hp.lift_exists g).choose_spec _ _ hx

end ANNS.ChapterIII.Bidegree.FiberHodge
