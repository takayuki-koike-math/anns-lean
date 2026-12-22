module

public import ANNS.ChapterIII.PrincipalStalks
public import ANNS.ChapterIII.NormalCurveSource
public import ANNS.ChapterIII.CurvePrimePoints

/-! # ANNS III.2.71–72. On a smooth curve a coherent ideal of thin support is invertible. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}


set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Dimension
open scoped ENat
namespace Curve

variable (h : IsComplexManifold R) (b : PureDim R 1)

theorem dedekind (O : Type) [CommRing O] [IsNoetherianRing O] [IsDomain O]
    [IsIntegrallyClosed O] (hd : ringKrullDim O ≤ 1) : IsDedekindDomain O := by
  let _ : Ring.KrullDimLE 1 O := Ring.krullDimLE_iff.mpr (by simpa using hd)
  let _ : Ring.DimensionLEOne O :=
    ⟨fun {P} hp hi => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance P hp hi⟩
  let _ : IsDedekindRing O := IsDedekindRing.mk
  exact IsDedekindDomain.mk

include h b in
theorem principal (I : DefiningIdeal R) (x : R.space) : (I.atPoint x).IsPrincipal := by
  let _ := (example_2_31_i h).noetherian x
  have hN := CurveNormalization.smooth_normal (R := R) (x := x) ⟨1,b x⟩
  let _ := hN.1
  let _ := hN.2
  have hd : localDim R x ≤ 1 := by rw [Dimension.smooth (b x)]; simp
  let _ := dedekind (LocalRing R x) hd
  infer_instance

include h b in
theorem invertible (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    Modules.Invertible I.asModule :=
  invertible_of_principal_stalks h hi.1 (hn.dense h hi.1) (principal h b I)

end Curve

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
