module

public import ANNS.ChapterIII.KodairaPair
public import ANNS.ChapterIII.KodairaLogPole
public import ANNS.ChapterIII.NadelMonotone
public import ANNS.ChapterIII.RemovablePshAlgebra

/-! # ANNS III.2.136. Vanishing for the tensor product in (191) via III.2.135 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


open scoped ContDiff

theorem constant_exhaustion (A : Atlas X) [CompactSpace X] :
    Fundamental.Metric.PshExhaustion A (fun _ => 0) :=
  ⟨fun x _ => (show ContDiffAt ℝ ∞ (fun _ : H (A.dim x) => (0 : ℝ)) ((A.chart x).e x) from contDiffAt_const),A.psh_constant univ (↑(0 : ℝ)),fun _ => isClosed_closure.isCompact⟩

open PointBlowup Multiplier
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
    {b : A.Pure n} (g : Fundamental.Metric b)
    (M F : HolBundle.Object A 1) (eF : Tangent.omegaWith b n F ≅ M.sheaf)
    {σ : F.data.SingularMetric} {a : ℕ → F.data.Metric}
    (hg : g.Kahler) (ha : IncreasesTo g a σ)
    (hk : ∀ j,SmoothCurvatureLower g (a j) (fun _ => 1))


include hg ha hk eF in
theorem nadel_one : H1Zero ((σ.multiplier g).tensorWith M.sheaf) := by
  have h := theorem_2_135_monotone g F hg (constant_exhaustion A) continuous_const
    (fun _ => zero_lt_one) ha hk
  let I := (σ.multiplier g).asModule
  let e : (Modules.tensor I).obj (Tangent.omegaWith b n F) ≅ (σ.multiplier g).tensorWith M.sheaf :=
    (Modules.tensor I).mapIso eF ≪≫ HolBundle.swap M.sheaf I
  exact (h 1 (by decide)).of_iso ((sheafCohomology _ _ ⊤ 1).mapIso e.symm)
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
