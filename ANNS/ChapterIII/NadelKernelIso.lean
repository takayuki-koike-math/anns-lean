module

public import ANNS.ChapterIII.NadelZeroKernel

/-! # ANNS III.2.135. The zeroth term of the resolution as an additive sheaf -/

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


open VectorResolution

abbrev weightedSource (p : ℕ) :=
  LocalDeRham.Vector.sheaf (TopCat.of X) (kernelModule g h H₀ p)

def tensorEncode (U : Opens X) :
    sec ((s.multiplier g).tensorWith Q.sheaf) U ≃+
      (weightedSource g h H₀ p).obj.obj (Opposite.op U) := by
  letI := b.charted
  letI := b.real ∞
  exact (atZero g h E H₀ U).trans (closedSections (diagram g h H₀ p) U).symm.toAddEquiv

theorem tensorEncode_read (U : Opens X) (t : sec ((s.multiplier g).tensorWith Q.sheaf) U) :
    letI := b.charted
    letI := b.real ∞
    VectorResolution.read (diagram g h H₀ p) U (tensorEncode g h E H₀ U t) =
      (atZero g h E H₀ U t).val := by
  let := b.charted
  let := b.real ∞
  exact congrArg Subtype.val ((closedSections (diagram g h H₀ p) U).apply_symm_apply
    (atZero g h E H₀ U t))

theorem tensorEncode_natural (i : T ≤ U) (t : sec ((s.multiplier g).tensorWith Q.sheaf) U) :
    tensorEncode g h E H₀ T (resM i t) =
      (weightedSource g h H₀ p).obj.map (homOfLE i).op (tensorEncode g h E H₀ U t) := by
  let := b.charted
  let := b.real ∞
  apply VectorResolution.read_injective (diagram g h H₀ p) T
  rw [tensorEncode_read,VectorResolution.read_restrict,tensorEncode_read]
  exact atZero_restrict g h E H₀ i t

def idealFirstIso :
    (SheafOfModules.toSheaf _).obj ((s.multiplier g).tensorWith Q.sheaf) ≅
      kernelSheaf g h H₀ p := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun U => AddEquiv.toAddCommGrpIso
      (tensorEncode g h E H₀ U.unop)) ?_)
  intro U T i
  apply ConcreteCategory.hom_ext
  exact fun v => tensorEncode_natural g h E H₀ i.unop.le v

/-- The order of the factors agrees with the statement of III.2.135. -/
def kernelIso :
    (SheafOfModules.toSheaf _).obj ((Modules.tensor (s.multiplier g).asModule).obj Q.sheaf) ≅
      kernelSheaf g h H₀ p :=
  (SheafOfModules.toSheaf _).mapIso (HolBundle.swap _ _) ≪≫ idealFirstIso g h E H₀


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
