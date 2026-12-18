module

public import Oka.TopDegreeUniversal
public import Oka.AnalyticSpaceCohomologySpecialization
public import Oka.DenseFrames
public import Oka.AnalyticSpaceReduced

/-! Top base change identifies the actual fibre group with the residue of the direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {y : Y}
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
include h m b

theorem beta : Function.Bijective (Cohomology.beta f M q y) :=
  (Cohomology.beta_bijective f M q y).mpr
    (arbitrary h m (pointIn y) (fun _ => b))

def residueEquiv : ↥(Cohomology.group f M q y) ≃ₗ[ℂ] Cohomology.residue f M q y :=
  (LinearEquiv.ofBijective _ (beta h m b)).symm

theorem rank : Cohomology.dimension f M q y =
    LocalRank.size Y.T Y.scalars ((image f q).obj M) y :=
  (residueEquiv h m b).finrank_eq

theorem zero_iff : Cohomology.dimension f M q y = 0 ↔
    y ∉ moduleSupport ((image f q).obj M) := by
  rw [rank h m b]
  exact LocalRank.size_zero Y.T Y.scalars _ y Y.atlas
    (RingHom.ext Y.reduce_constant) (on_support f h m q).1

theorem nonvanishing : y ∈ moduleSupport ((image f q).obj M) ↔
    Nontrivial ↥(Cohomology.group f M q y) := by
  let := Cohomology.fibre_finite f M q y h m
  rw [← Module.finrank_pos_iff (R := ℂ), Nat.pos_iff_ne_zero]
  exact not_not.symm.trans (not_congr (zero_iff h m b)).symm
end Oka.Grauert.AnalyticSpace.TopDegree
