module

public import Oka.NormalizeBranchAtlas
public import Oka.NormalizeNormal
public import Oka.NormalizeRegularChart

/-! Construction of the normalization as a finite holomorphic surjection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- Intrinsic specification of a normalization. The regular part is dense
on the source as well, ruling out extraneous components above the singular set.
Normality is formulated by extension of locally bounded holomorphic germs. -/
structure IsNormalization {j : TopCat.of Y ⟶ TopCat.of X} (_g : Grauert.Map B A j) : Prop where
  target : Atlas A
  source : Atlas B
  normal : Normal B
  proper : IsProperMap j
  onto : Function.Surjective j
  finite : FiniteOver j
  dense : Dense (j ⁻¹' reg A)
  regular : Chart (onOpen B (pre j (regularOpen A))) (onOpen A (regularOpen A))
    (Locality.part j (regularOpen A))

variable [T2Space X] [LocallyCompactSpace X]

/-- Normalization of an arbitrary reduced complex space. -/
theorem normalization (a : Atlas A) : IsNormalization (projectionMap A) where
  target := a
  source := atlas a
  normal := normal a
  proper := proper A
  onto := onto a
  finite := finite_over a
  dense := main_dense a
  regular := regular_chart a
end Oka.Grauert.Normalize
