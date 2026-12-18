module

public import Oka.ProperBaseConnecting
public import Oka.FiniteComparisonStep

/-! Boundary maps for cohomology of the actual topological inverse image on a fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} (f : TopCat.of X ⟶ TopCat.of Y)
variable (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

attribute [local instance] CompactTrace.left CompactTrace.right

variable {C D : ShortComplex (SheafOfModules.{0} R)}
variable (e : C.ShortExact) (k : D.ShortExact) (q : ℕ)

abbrev traceRow (C : ShortComplex (SheafOfModules.{0} R)) :=
  (C.map (SheafOfModules.toSheaf R)).map (ClosedSupport.inverseImage (CompactTrace.incl (Fiber f p)))

abbrev fibreBoundary : target f p C.X₃ q →+ target f p C.X₁ (q+1) :=
  Sheaf.H.δ (CompactTrace.module_exact e (Fiber f p)) q (q+1) rfl

theorem fibreBoundary_exact (x : target f p C.X₃ q) :
    fibreBoundary f p e q x = 0 ↔ ∃ y, rightMap f p C.g q y = x :=
  FiniteComparison.delta_iff (CompactTrace.module_exact e (Fiber f p)) x

def traceArrow (a : C ⟶ D) : traceRow f p C ⟶ traceRow f p D :=
  (ClosedSupport.inverseImage (CompactTrace.incl (Fiber f p))).mapShortComplex.map
    ((SheafOfModules.toSheaf R).mapShortComplex.map a)

theorem fibreBoundary_natural (a : C ⟶ D) (x : target f p C.X₃ q) :
    fibreBoundary f p k q (rightMap f p a.τ₃ q x) =
      rightMap f p a.τ₁ (q+1) (fibreBoundary f p e q x) :=
  Sheaf.H.δ_naturality _ _ rfl (CompactTrace.module_exact e (Fiber f p))
    (CompactTrace.module_exact k (Fiber f p)) (traceArrow f p a) x

theorem fibreBoundary_onto [T2Space X] (h : IsCompact (Fiber f p)) [Injective C.X₂] :
    Function.Surjective (fibreBoundary f p e q) := by
  intro x
  have hz := CompactTrace.injective h C.X₂ q
  exact Sheaf.H.longSequence_exact₁ (CompactTrace.module_exact e (Fiber f p)) x (hz.elim _ _) rfl
end Oka.Grauert.ProperBase
