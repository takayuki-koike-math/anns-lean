module

public import ANNS.ChapterIII.DolbeaultPairColumns

/-! # ANNS III.2.120. Local smooth representatives of distributional solutions of the Dolbeault Laplacian -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault ANNS.EllipticLocal AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {p q} (a : P.Inside ⊤) {y : Paired.Model a.val.dim}

theorem pairing_inject (v : D.Global p q) (i : Rows a p q) (φ : RTest a.val.domain) :
    pairing g h D v (inject D a i φ) = ∫ y, coefficient g h D a v i y * φ y := by
  refine pairing_columns g h D a _ _ (carriage_sub a φ.tsupport_subset)
    (Or.inl (inject_support D a i φ (Subset.refl _))) _
    (fun y hy ↦ by rw [show φ y = 0 from φ.zero_on_compl hy,mul_zero]) ?_
  intro y hy
  simp [components,detect_inject D a _ _ _ hy]

variable (L : D.Global p q →L[ℂ] ℂ)

def SmoothDensity (W : Set (Paired.Model a.val.dim)) (f : Data a p q) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ i : Rows a p q, ∀ φ : RTest a.val.domain, tsupport φ ⊆ W →
    L (inject D a i φ) = ∫ y, f i y * φ y

theorem local_regular (v : D.Global p q)
    (he : ∀ u, L (onGlobal g h D p q u) = pairing g h D v u)
    (hy : y ∈ Domain a) :
    ∃ W : Set (Paired.Model a.val.dim), IsOpen W ∧ y ∈ W ∧ W ⊆ Domain a ∧
      ∃ f : Data a p q, SmoothDensity D a L W f := by
  let f : Data a p q := fun i y ↦ conj (coefficient g h D a v i y)
  have hf (i) : ContDiffOn ℝ ∞ (f i) (Domain a) :=
    Complex.conjCLE.contDiff.comp_contDiffOn (coefficient_smooth g h D a v i)
  have hp (i : Rows a p q) (φ : RTest a.val.domain) :
      L (onGlobal g h D p q (inject D a i φ)) = testPair (f i) φ := by
    rw [he,pairing_inject]
    simp [testPair,f]
  obtain ⟨W,ho,hw,hs,b,hb,hr⟩ := regular_probes g h D a L hf hp hy
  refine ⟨W,ho,hw,hs,fun i y ↦ conj (b i y),
    fun i ↦ Complex.conjCLE.contDiff.comp (hb i),fun i φ ht ↦ ?_⟩
  have e := hr i φ φ.contDiff φ.hasCompactSupport ht
  rw [distributionValue_test] at e
  exact e

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
