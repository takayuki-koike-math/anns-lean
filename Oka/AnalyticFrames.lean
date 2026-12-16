module

public import Oka.StalkGenerationOpen

/-! Local frames on a possibly nonreduced base, expressed as isomorphisms of sheaves on the slice. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable {I J : Type}
open SiteSections


def Frame [Fintype I] (s : I → Sec M U) : Prop :=
  Generates M s ∧ ∀ {V : Opens Y} (i : V ≤ U) (a : Row S I V),
    Equation M s i a → a = 0

def FreeNear (M : SheafOfModules.{0} S) (p : Y) (r : ℕ) : Prop :=
  ∃ (U : Opens Y), p ∈ U ∧ ∃ (I : Type) (_ : Fintype I), Fintype.card I = r ∧
    Nonempty (M.over U ≅ SheafOfModules.free (R := S.over U) I)

variable (s : I → Sec M U)

def freeMap : SheafOfModules.free (R := S.over U) I ⟶ M.over U :=
  (M.over U).freeHomEquiv.symm (fun i => sectionOver M U (s i))

theorem freeMap_cols : cols M U (freeMap s) = s := by
  funext i
  have e := congrArg (fun a : (M.over U).sections => a.val (op (sliceTop U)))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (fun j => sectionOver M U (s j)) i)
  refine Eq.trans ?_ (rst_id M (s i))
  unfold cols
  rw [← freeSection_eq_basis]
  exact e

theorem epi_of_generates (hs : Generates M s) : Epi (freeMap s) := by
  apply freeHom_epi_of_covering_span
  intro V t
  apply over_cover_of_local
  intro p hp
  obtain ⟨W,i,hw,he⟩ := hs V.hom.le t p hp
  let D : Over U := Over.mk (homOfLE (i.trans V.hom.le))
  exact ⟨D,Over.homMk (homOfLE i),he,hw⟩

variable [Fintype I]

theorem isIso_of_frame (hs : Frame s) : IsIso (freeMap s) := by
  have : Epi (freeMap s) := epi_of_generates s hs.1
  have : Mono (freeMap s) := by
    apply (SheafOfModules.forget (S.over U)).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro V
    change Function.Injective ((freeMap s).val.app (op V.unop))
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e := (kernel_eq M U (freeMap s) V.unop x).mp hx
    rw [freeMap_cols] at e
    have hzero := hs.2 _ _ e
    apply free_section_ext (S.over U) V.unop
    intro i
    rw [show freeCoordinate (S.over U) V.unop i 0 = 0 from map_zero _]
    exact congrFun hzero i
  exact isIso_of_mono_of_epi _

def trivialization (hs : Frame s) :
    M.over U ≅ SheafOfModules.free (R := S.over U) I :=
  let _ := isIso_of_frame s hs
  (asIso (freeMap s)).symm


variable (e : M.over U ≅ SheafOfModules.free (R := S.over U) I)

theorem frame_of_iso : Frame (cols M U e.inv) := by
  constructor
  · intro V i x p hp
    let T : Over U := Over.mk (homOfLE i)
    let y := e.hom.val.app (op T) x
    have h : e.inv.val.app (op T) y = x := by
      change (e.hom ≫ e.inv).val.app (op T) x = x
      rw [e.hom_inv_id]
      rfl
    refine ⟨V,le_rfl,hp,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨fun j => freeCoordinate (S.over U) T j y,?_⟩⟩
    rw [rst_id]
    rw [freeHom_apply] at h
    exact (Finset.sum_congr rfl (fun j _ => congrArg
      (fun z => freeCoordinate (S.over U) T j y • z) (cols_eq M U e.inv T j))).trans h
  · intro V i a ha
    let T : Over U := Over.mk (homOfLE i)
    have he := (coords_eq M U e.inv T a).mpr ha
    have hz := congrArg (e.hom.val.app (op T)) he
    rw [map_zero] at hz
    change (e.inv ≫ e.hom).val.app (op T) _ = _ at hz
    rw [e.inv_hom_id] at hz
    change freeVector (S.over U) T a = 0 at hz
    funext j
    have eq := congrArg (freeCoordinate (S.over U) T j) hz
    rw [freeCoordinate_vector] at eq
    exact eq.trans (map_zero _)

end Oka.Grauert.LocalRank
