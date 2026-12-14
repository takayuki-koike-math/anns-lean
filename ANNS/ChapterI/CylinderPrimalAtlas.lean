module

public import ANNS.ChapterI.FlatCylinderCohomology
public import ANNS.ChapterI.CompactCylinderIsomorphism

/-! # I.8.46. The product atlas in the actual pullback bundle. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatCylinder

open Bundle CousinData BundleConnection.Primal FormHomotopy CompactCylinder
set_option synthInstance.maxHeartbeats 550000
set_option synthInstance.maxSize 65536
variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℝ × E)
local notation "Fib" => (Fin r → ℂ)
attribute [local instance] FlatMaps.charts FlatMaps.smooth
local notation "π₀" => (FlatMaps.projection ℝ M)
local notation "C₀" => (Cocycle.pullback c π₀)
local notation "c₀" => (Cocycle.pullback_isFlat c π₀ hc)


def product : SmoothBundle.AdaptedCenters (E:=ℝ × E) Fib (Cocycle.NativeFiber C₀ (F:=Fib) c₀) where
  Index := A.Index
  countable := A.countable
  point i := (0,A.point i)
  covers := by
    rintro ⟨t,x⟩
    obtain ⟨i,hx,hi⟩ := A.covers x
    exact ⟨i,⟨mem_univ _,hx⟩,hi⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chart_target (i : A.Index) (z : ℝ × E) :
    z ∈ ((product c hc A).chart i).target ↔ z.2 ∈ (A.chart i).target := by
  rw [SmoothBundle.AdaptedCenters.chart,SmoothBundle.AdaptedCenters.chart]
  simp only [OpenPartialHomeomorph.restr_target,
    (trivializationAt _ _ _).open_baseSet.interior_eq]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨mem_univ _,h.1⟩,h.2⟩⟩

theorem chart_symm (i : A.Index) (z : ℝ × E) :
    ((product c hc A).chart i).symm z=(z.1,(A.chart i).symm z.2) := rfl

def raw (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p) (x : M) :
    E [⋀^Fin p]→L[ℝ] Fib := α x

def rawCylinder (α : Section (E:=ℝ × E) (B:=Cocycle.NativeFiber C₀ (F:=Fib) c₀) p) (z : ℝ × M) :
    (ℝ × E) [⋀^Fin p]→L[ℝ] Fib := α z

def cylinderSection (φ : ℝ × M → (ℝ × E) [⋀^Fin p]→L[ℝ] Fib) :
    Section (E:=ℝ × E) (B:=Cocycle.NativeFiber C₀ (F:=Fib) c₀) p := φ

def baseSection (φ : M → E [⋀^Fin p]→L[ℝ] Fib) :
    Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p := φ

end ANNS.FlatCylinder
