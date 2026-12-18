module

public import Oka.LerayBoundaryLinear

/-! Restriction to the inverse-image sheaf on a fibre, and the normalized Leray germ. Both commute with connecting maps. -/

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

abbrev restrict (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (M : SheafOfModules.{0} R)
    (q : ℕ) : (under M).H q →+ target f p M q :=
  CohomologyPull.pull (CompactTrace.incl (Fiber f p)) (under M) q

def atPoint (q : ℕ) :
    let _ := Serre.complexModule ((pull σ ⊤).comp c) M q
    (under M).H q →ₗ[ℂ] source σ c p M q := by
  let _ := Serre.complexModule ((pull σ ⊤).comp c) M q
  let _ := Serre.sectionsModule c (im σ M q)
  exact (globalMap c p _).comp (LerayBoundary.linear σ c M q)

theorem atPoint_apply (q : ℕ) (x : (under M).H q) :
    atPoint σ c p M q x =
      germ c (im σ M q) (show p ∈ (⊤ : Opens Y) from trivial) (edge σ M q x) := rfl

theorem delta (q : ℕ) (x : (under C.X₃).H q) :
    restrict f p C.X₁ (q+1) (vert e q x) =
      fibreBoundary f p e q (restrict f p C.X₃ q x) :=
  CohomologyPull.delta (CompactTrace.incl (Fiber f p)) (under_exact e) q x

theorem boundary_point (q : ℕ) (x : (under C.X₃).H q) :
    boundary σ c p e q (atPoint σ c p C.X₃ q x) =
      atPoint σ c p C.X₁ (q+1) (vert e q x) := by
  rw [atPoint_apply,atPoint_apply,boundary,morph_germ,connecting_edge]

variable {M} in
theorem natural (v : M ⟶ N) (q : ℕ) (x : (under M).H q) :
    restrict f p N q (Sheaf.H.map (Canonical.mapAb v) q x) =
      rightMap f p v q (restrict f p M q x) :=
  CohomologyPull.natural (CompactTrace.incl (Fiber f p)) q (Canonical.mapAb v) x
end Oka.Grauert.TraceRestriction
