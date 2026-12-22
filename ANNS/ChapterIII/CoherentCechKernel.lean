module

public import ANNS.ChapterIII.CoherentCechRestriction

/-! # III.2.173. Classes and the degree-zero kernel without any covering hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology

open OrderedCech.Comparison

/-- We also need degree zero for a family whose union can be smaller than X. -/
theorem rep_zero (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (c : K.X 0)
    (hc : K.d 0 1 c = 0) (hz : classOf K 0 c hc = 0) : c = 0 := by
  let z := K.cyclesMk (i := 0) c 1 (by simp) hc
  have e : K.iCycles 0 z = c := K.i_cyclesMk _ _ _ _
  have h := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ 0 0)) (K.homologyIsCokernel 0 0 (by simp))
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp h z hz
  have hc' : K.d 0 0 b = c := (ConcreteCategory.congr_hom (K.toCycles_i 0 0) b).symm.trans
    ((congrArg (K.iCycles 0) hb).trans e)
  rw [K.shape 0 0 (by simp)] at hc'
  exact hc'.symm

theorem cl_zero (a : Cochains M U 0) (ha : outgoing M U 0 a = 0)
    (hz : cl (F := ab M) (U := U) a ha = 0) : a = 0 := by
  have hc : (OrderedCech.complex (ab M).obj U).d 0 1 a = 0 := by
    change coboundary (ab M).obj U 0 a = 0 at ha
    rw [coboundary_eq] at ha
    exact ha
  exact rep_zero (OrderedCech.complex (ab M).obj U) a hc hz

variable (M U)

def toClass (q : ℕ) : Cycles M U q →+ Hc (ab M) U q :=
  AddMonoidHom.ofMapSub (fun x ↦ cl (F := ab M) (U := U) x.val x.property)
    (fun x y ↦ cl_sub (F := ab M) (U := U) x.val y.val x.property y.property)

theorem toClass_onto (q : ℕ) : Function.Surjective (toClass M U q) := by
  intro z
  obtain ⟨a,h,rfl⟩ := cl_surj z
  exact ⟨⟨a,h⟩,rfl⟩

theorem toClass_zero (q : ℕ) (a : Cycles M U q) :
    toClass M U q a = 0 ↔ a ∈ (boundaries M U q).range := by
  cases q with
  | zero =>
    have z (x : Cochains M U (0-1)) : boundaries M U 0 x = 0 :=
      Subtype.ext (show (0 : Cochains M U 0) = 0 from rfl)
    constructor
    · intro h
      exact ⟨0,(z _).trans (Subtype.ext (cl_zero a.val a.property h).symm)⟩
    · rintro ⟨x,rfl⟩
      exact (congrArg (toClass M U 0) (z x)).trans (map_zero _)
  | succ n =>
    rw [show toClass M U (n+1) a = cl (F := ab M) (U := U) a.val a.property from rfl,
      cl_zero_iff]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,Subtype.ext hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,congrArg Subtype.val hx⟩

end ANNS.ChapterIII.SectionTopology.Cech

