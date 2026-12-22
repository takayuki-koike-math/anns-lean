module

public import ANNS.ChapterIII.PointSheafSections

/-! # ANNS III.2, (197). From a local generator of a point quotient to its global dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Descent.Frame (sec resR resM)
open KodairaEmbedding
variable {M N : Mod R} {U V W : Opens R.space} {x : R.space}

abbrev constOn (R : LocRingSpC) (U : Opens R.space) (a : ℂ) : Sections R.space U :=
  resR (X:=R.space.toRingedSpace) (T:=⊤) (D:=U) le_top (R.scalar a)

theorem AtPoint.size [T1Space R.space] (h : AtPoint M x) (hx : x ∈ V) (w : sec M V)
    (hn : w ≠ 0) (hg : ∀ t : sec M ⊤,∃ (a : ℂ) (W : Opens R.space) (i : W ≤ V),
      x ∈ W ∧ resM le_top t = constOn R W a • resM i w) : SkyscraperSize R M := by
  obtain ⟨u,hu⟩ := h.extend hx w
  have hne : u ≠ 0 := by
    rintro rfl
    exact hn (hu.symm.trans (map_zero _))
  let _ := Scalar.scalars R.scalar ((sections R).obj M)
  let _ : Module ℂ (sec M ⊤) := Scalar.scalars R.scalar ((sections R).obj M)
  let F : ℂ →ₗ[ℂ] ((sections R).obj M) := LinearMap.toSpanSingleton ℂ _ u
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    change z • (u : (sections R).obj M) = 0 at hz
    exact (smul_eq_zero.mp hz).resolve_right hne
  have hsur : Function.Surjective F := by
    intro t
    obtain ⟨a,W,i,hw,e⟩ := hg t
    refine ⟨a,h.inj (U:=⊤) le_top hw ?_⟩
    change resM (D:=W) le_top (R.scalar a • u) = resM le_top t
    rw [res_smul,e,← hu,res_comp]
  exact CurveIndex.size R (LinearEquiv.ofBijective F ⟨hinj,hsur⟩).symm h.flabby

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex