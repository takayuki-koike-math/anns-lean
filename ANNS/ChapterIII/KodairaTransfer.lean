module

public import ANNS.ChapterIII.KodairaChartWeight

/-! # ANNS III.2.136. Transfer of local Hessian bounds to the global Hermitian form -/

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


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


open Atlas.Pure
variable {b : A.Pure n} (g : Fundamental.Metric b)

theorem transfer {v : X → ℝ} (hv : A.RealCOn ∞ v univ) (hy : y ∈ P.d.source)
    (hl : Lower (b.matrixIn g.val P.d (P.d y))
      (Strict.matrix (v ∘ P.d.symm) (P.d y)) C) :
    Lower (g.val y) (hessianAt b v y) C := by
  have ht := P.d.map_source hy
  have he : b.matrixIn (hessianAt b v) P.d (P.d y) =
      Strict.matrix (v ∘ P.d.symm) (P.d y) :=
    Fundamental.Metric.globalLevi_chart (h := b) hv P.chart ht
  rw [← he] at hl
  apply (Sylvester.posSemidef_pull _ (b.toPoint_ne P.chart ht)).mp
  simpa only [Lower,matrixIn,pull,P.d.left_inv hy,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] using hl

theorem in_patch (hs : p ∈ P.K) (hy : y ∈ P.d.source) (ht : t ≠ 0)
    (hl : Lower (b.matrixIn g.val P.d (P.d y))
      (Strict.matrix (dampedLog (P.χ ∘ P.d.symm) α (P.d p) t) (P.d y)) C) :
    Lower (g.val y) (hessianAt b (P.weight α p t) y) C := by
  apply P.transfer g (P.smooth_weight hs ht α) hy
  rw [Strict.matrix,same_hessian (P.on_chart hy α p t)]
  exact hl

theorem nonnegative (hn : R.PosSemidef) (hg : G.PosDef) (hc : 0 ≤ C) :
    Lower G R C :=
  hn.add (hg.posSemidef.smul (Complex.nonneg_iff.mpr ⟨hc,rfl⟩))

theorem away (hy : y ∉ tsupport P.χ) (hc : 0 ≤ C) :
    Lower (g.val y) (hessianAt b (P.weight α p t) y) C := by
  apply nonnegative _ (g.property.1 y) hc
  have h : P.weight α p t ∘ (b.coord y).symm =ᶠ[𝓝 (b.coord y y)] (fun _ => (0:ℝ)) :=
    (P.off hy α p t).comp_tendsto ((b.coord y).tendsto_symm (b.mem y))
  rw [hessianAt,Strict.matrix,same_hessian h]
  apply (proposition_2_81 isOpen_univ (f := fun _ : H n => (0:ℝ)) contDiffOn_const).mp
    _ _ trivial
  exact Plurisubharmonic.constant _ _
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
