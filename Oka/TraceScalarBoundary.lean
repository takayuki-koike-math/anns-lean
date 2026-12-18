module

public import Oka.TraceScalarCohomology
public import Oka.CompactTraceExact

/-! Linearity of the connecting homomorphism for the ring of sections on any neighbourhood of the trace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceScalar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan CompactTrace
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W D : Opens X} {Z : Set X}
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (i : Z ⊆ D) (a : Coeff R D)

attribute [local instance] CompactTrace.left CompactTrace.right
variable {C : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)

theorem delta (q : ℕ) (x : group Z C.X₃ q) :
    Sheaf.H.δ (CompactTrace.module_exact h Z) q (q+1) rfl (endomorphism C.X₃ i a q x) =
      endomorphism C.X₁ i a (q+1) (Sheaf.H.δ (CompactTrace.module_exact h Z) q (q+1) rfl x) := by
  let T := (C.map (SheafOfModules.toSheaf R)).map (ClosedSupport.inverseImage (incl Z))
  let f : T ⟶ T := ShortComplex.homMk (actionOn _ i a) (actionOn _ i a) (actionOn _ i a)
    (natural i a C.f) (natural i a C.g)
  exact Sheaf.H.δ_naturality q (q+1) rfl (CompactTrace.module_exact h Z)
    (CompactTrace.module_exact h Z) f x

def boundary (i : Z ⊆ D) (q : ℕ) :
    let _ := moduleOn C.X₃ i q
    let _ := moduleOn C.X₁ i (q+1)
    group Z C.X₃ q →ₗ[Coeff R D] group Z C.X₁ (q+1) := by
  let _ := moduleOn C.X₃ i q
  let _ := moduleOn C.X₁ i (q+1)
  exact { Sheaf.H.δ (CompactTrace.module_exact h Z) q (q+1) rfl with
    map_smul' := fun a => delta i a h q }
end Oka.Grauert.TraceScalar
