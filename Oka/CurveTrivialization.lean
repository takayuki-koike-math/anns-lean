module

public import Oka.CurveGenerators

/-! A frame gives a categorical isomorphism with the free sheaf over the slice site. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}


open SiteSections
variable (s : I → Sec N U)

def presentation : SheafOfModules.free (R := B.R.over U) I ⟶ N.over U :=
  (N.over U).freeHomEquiv.symm (fun i => sectionOver N U (s i))

theorem columns : cols N U (presentation s) = s := by
  funext i
  have e := congrArg (fun a : (N.over U).sections => a.val (op (sliceTop U)))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (fun j => sectionOver N U (s j)) i)
  refine Eq.trans ?_ (rst_id N (s i))
  unfold cols
  rw [← freeSection_eq_basis]
  exact e

theorem epi_of_generates (hs : Generates N s) : Epi (presentation s) := by
  apply freeHom_epi_of_covering_span
  intro V t
  apply over_cover_of_local
  intro p hp
  obtain ⟨W,i,hw,he⟩ := hs V.hom.le t p hp
  let D : Over U := Over.mk (homOfLE (i.trans V.hom.le))
  exact ⟨D,Over.homMk (homOfLE i),he,hw⟩

variable [Fintype I]

theorem isIso_of_frame (hs : Frame s) : IsIso (presentation s) := by
  have : Epi (presentation s) := epi_of_generates s hs.1
  have : Mono (presentation s) := by
    apply (SheafOfModules.forget (B.R.over U)).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro V
    change Function.Injective ((presentation s).val.app (op V.unop))
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e := (kernel_eq N U (presentation s) V.unop x).mp hx
    rw [columns] at e
    have hzero := hs.2 _ _ e
    apply free_section_ext (B.R.over U) V.unop
    intro i
    rw [show freeCoordinate (B.R.over U) V.unop i 0 = 0 from map_zero _]
    exact congrFun hzero i
  exact isIso_of_mono_of_epi _

def trivialization (hs : Frame s) :
    N.over U ≅ SheafOfModules.free (R := B.R.over U) I :=
  let _ := isIso_of_frame s hs
  (asIso (presentation s)).symm

theorem FreeNear.trivial {r : ℕ} (h : FreeNear N p r) :
    ∃ U : Opens Y, p ∈ U ∧ ∃ (J : Type) (_ : Fintype J), Fintype.card J = r ∧
      Nonempty (N.over U ≅ SheafOfModules.free (R := B.R.over U) J) := by
  obtain ⟨V,hv,J,fJ,t,he,ht⟩ := h
  exact ⟨V,hv,J,fJ,he,⟨trivialization t ht⟩⟩

end Oka.Grauert.Curve
