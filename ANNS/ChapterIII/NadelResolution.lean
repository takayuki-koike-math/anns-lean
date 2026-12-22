module

public import ANNS.ChapterIII.NadelFine
public import ANNS.ChapterIII.DolbeaultUnderlying
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # ANNS III.2.135. Reduction of vanishing to the local lemma in positive degrees -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
variable (ha : IncreasesTo g a s)


open ANNS.NonnegativeCohomology ANNS.ChapterII.FunctionRegularity
set_option maxHeartbeats 2800000

abbrev kernelModule (p : ℕ) : SheafOfModules.{0} (Coeff (TopCat.of X)) :=
  letI := b.charted
  letI := b.real ∞
  (diagram g h ha p).H0

def LocalExact (s : P.SingularMetric) (p : ℕ) : Prop :=
  ∀ (q : ℕ) (U : Opens X) (x : X), x ∈ U →
    ∀ t : P.CurrentForm U p (q+1), Weighted g h s t → P.currentDbar U p (q+1) t = 0 →
      ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U) (v : P.CurrentForm V p q),
        Weighted g h s v ∧ P.currentDbar V p q v = P.restrictCurrent p (q+1) i t

theorem primitives (hL : LocalExact g h s p) :
    letI := b.charted
    (diagram g h ha p).Primitives := by
  let := b.charted
  intro q U x hx t ht
  change graphSpace g h ha U p (q+1) at t
  have hz : P.currentDbar U p (q+1) t.val = 0 := congrArg Subtype.val ht
  obtain ⟨V,hy,i,v,hv,he⟩ := hL q U x hx t.val t.property.1 hz
  have hm : v ∈ graphSpace g h ha V p q :=
    ⟨hv,by rw [he]; exact restrict_weighted g h t.property.1 i⟩
  exact ⟨V,hy,i,⟨v,hm⟩,Subtype.ext he⟩

theorem resolution (hL : LocalExact g h s p) :
    letI := b.charted
    letI := b.real ∞
    LocalResolution (Coeff (TopCat.of X)) (localToSmooth 𝓘(ℝ,H n) (TopCat.of X) ⊤)
      (diagram g h ha p).K (diagram g h ha p).ι := by
  let := b.charted
  let := b.real ∞
  exact (diagram g h ha p).resolution (primitives g h ha hL)

abbrev weightedH (p q : ℕ) :=
  Cohomology (C := fun j => ↥(graphSpace g h ha ⊤ p j)) (graphD g h ha ⊤ p) (graph_square g h ha ⊤ p) q

def comparisonH (hL : LocalExact g h s p) (q : ℕ) :
    (LocalDeRham.H (TopCat.of X) q).obj (kernelModule g h ha p) ≃ₗ[ℂ] weightedH g h ha p q := by
  let := b.charted
  let := b.real ∞
  exact (diagram g h ha p).ordinary (resolution g h ha hL) q

abbrev kernelSheaf (p : ℕ) :=
  (SheafOfModules.toSheaf (Coeff (TopCat.of X))).obj (kernelModule g h ha p)

private theorem pull_subsingleton {E F : Type} {e : AddCommGroup E} {f : AddCommGroup F}
    {M : @Module ℂ E _ e.toAddCommMonoid} {N : @Module ℂ F _ f.toAddCommMonoid}
    (i : E ≃ₗ[ℂ] F) (hF : Subsingleton F) : Subsingleton E :=
  ⟨fun x y => i.injective (hF.elim (i x) (i y))⟩

theorem kernel_vanishing_of_local (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) (hL : LocalExact g h s n) (q : ℕ) :
    Subsingleton ((kernelSheaf g h ha n).H (q+1)) := by
  have h₀ : Subsingleton (weightedH g h ha n (q+1)) :=
    subsingleton_of_primitives (C := fun j => ↥(graphSpace g h ha ⊤ n j))
      (graphD g h ha ⊤ n) (graph_square g h ha ⊤ n) q
      (graph_global g h ha hg hφ hc hp hs reg)
  have h₁ := pull_subsingleton (comparisonH g h ha hL (q+1)) h₀
  let e : ((LocalDeRham.H (TopCat.of X) (q+1)).obj (kernelModule g h ha n)) ≃+
      (kernelSheaf g h ha n).H (q+1) :=
    Underlying.compare (X := TopCat.of X) (kernelModule g h ha n) (q+1)
  exact ⟨fun x y => e.symm.injective (h₁.elim (e.symm x) (e.symm y))⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
