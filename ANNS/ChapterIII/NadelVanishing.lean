module

public import ANNS.ChapterIII.NadelKernelIso
public import ANNS.ChapterIII.OmegaDolbeault

/-! # ANNS III.2.135. Nadel vanishing with the same regularization input as III.2.113 -/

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

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral




open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame
variable {W : X → Type} [∀ y, AddCommGroup (W y)] [∀ y,Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
    (E : P.Encoding Q p) (d : P.Display)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (ha : E.adapted d)
open MeasureCoefficients


variable [T2Space X] {a : ℕ → P.Metric} (H₀ : IncreasesTo g a s)
open DefiningIdeal


open ANNS.ChapterII.LocalDeRham
set_option maxHeartbeats 2300000


variable (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x)

include hg hφ hc hp in
theorem vanishing (E : P.Encoding Q n) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) :
    Cartan.PositiveVanishing ((Modules.tensor (s.multiplier g).asModule).obj Q.sheaf) := by
  obtain ⟨a,δ,ha⟩ := reg hg ⟨φ,hφ⟩ hc hp hs
  let k := s.reference
  intro j hj
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  apply (Cartan.vanishing_iff _ (q+1)).mpr
  have hz := kernel_vanishing g k ha.increases hg hφ hc hp hs reg q
  let i := (Sheaf.functorH.{0} _ (q+1)).mapIso (kernelIso g k E ha.increases)
  have hi := ((ConcreteCategory.isIso_iff_bijective i.hom).mp inferInstance).1
  exact ⟨fun x y => hi (hz.elim (i.hom x) (i.hom y))⟩

end Nadel

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    (L : HolBundle.Object A 1) {σ : L.data.SingularMetric} {ρ η : X → ℝ}
    (hg : g.Kahler) (hρ : Fundamental.Metric.PshExhaustion A ρ)
    (hc : Continuous η) (hp : ∀ x,0 < η x) (hs : SingularLower g σ η)

include hg hρ hc hp hs

/-- III.2.135, p. 483. Positive degrees of the derived section functor from II.3.61.
The analytic input is precisely [De1, Theorem 9.1] as formulated for III.2.113. -/
theorem theorem_2_135 (reg : RegularizationInput g σ η) :
    Cartan.PositiveVanishing
      ((Modules.tensor (σ.multiplier g).asModule).obj (Tangent.omegaWith b n L)) :=
  Nadel.vanishing g hg hρ hc hp (Tangent.omegaEncoding b n L) hs reg

/-- For a metric equivalent almost everywhere to a smooth metric, the
regularization step is the constant sequence. -/
theorem theorem_2_135_smooth (k : L.data.Metric)
    (he : σ.Equivalent (SingularMetric.ofSmooth k)) :
    Cartan.PositiveVanishing
      ((Modules.tensor (σ.multiplier g).asModule).obj (Tangent.omegaWith b n L)) :=
  theorem_2_135 g L hg hρ hc hp hs (regularization_if_smooth g k he)


end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
