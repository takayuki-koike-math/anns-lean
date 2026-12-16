module

public import ANNS.ChapterII.OpenMVNatural

/-! # ANNS II.3.65–67. The Mayer–Vietoris boundary on cycles of any local resolution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


set_option maxRecDepth 4096

variable (h : U ⊔ V = ⊤)

include h in
abbrev localConnecting (q : ℕ) :
    (OpenH (U ⊓ V) q).obj F →ₗ[ℂ] (H X (q+1)).obj F :=
  ((toComplex X).map (OpenDerived.connecting (Coeff X) F h q)).hom

include k h in
def openBoundary (q : ℕ) :
    D.OpenCohomology (U ⊓ V) q →ₗ[ℂ] D.Cohomology (q+1) :=
  (D.ordinary k (q+1)).toLinearMap.comp
    ((localConnecting (F := F) h q).comp (D.localCompare k (U ⊓ V) q).symm.toLinearMap)

theorem openBoundary_apply (q : ℕ) (x : (OpenH (U ⊓ V) q).obj F) :
    D.openBoundary k h q (D.localCompare k (U ⊓ V) q x) =
      D.ordinary k (q+1) (localConnecting h q x) := by
  simp only [openBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

include h in
theorem open_split (q : ℕ) (c : D.OpenCycles (U ⊓ V) q) :
    ∃ (u : (D.P q).obj U) (v : (D.P q).obj V),
      D.restrictOpen (inf_le_left : U ⊓ V ≤ U) q u - D.restrictOpen inf_le_right q v = c.val := by
  obtain ⟨_,_,u,v,_,_,_,_,e⟩ :=
    OpenDerived.split_sections (Coeff X) (K := D.K) h q c.val (D.w q).fine
  exact ⟨u,v,e⟩

theorem openBoundary_lift (q : ℕ) (c : D.OpenCycles (U ⊓ V) q)
    (u : (D.P q).obj U) (v : (D.P q).obj V)
    (e : D.restrictOpen (inf_le_left : U ⊓ V ≤ U) q u - D.restrictOpen inf_le_right q v = c.val) :
    ∃ z : D.OpenCycles ⊤ (q+1),
      D.restrictOpen (le_top : U ≤ ⊤) (q+1) z.val = D.dOpen U q u ∧
      D.restrictOpen (le_top : V ≤ ⊤) (q+1) z.val = D.dOpen V q v ∧
      D.openBoundary k h q (D.openClass (U ⊓ V) q c) = D.openClass ⊤ (q+1) z := by
  obtain ⟨t,ht,hu,hv,hd⟩ := OpenDerived.boundary_lift (Coeff X) (D.fine_res k)
    (D.computes k ⊤) (D.computes k (U ⊓ V)) h q c.val (D.open_closed _ q c) u v e
  let z : D.OpenCycles ⊤ (q+1) := ⟨t,(D.open_d ⊤ (q+1) t).symm.trans ht⟩
  refine ⟨z,hu.trans (D.open_d U q u),hv.trans (D.open_d V q v),?_⟩
  rw [← D.local_class k,openBoundary_apply,← D.global_class k]
  apply congrArg (D.ordinary k (q+1))
  exact hd

theorem openBoundary_class (q : ℕ) (c : D.OpenCycles (U ⊓ V) q)
    (u : (D.P q).obj U) (v : (D.P q).obj V)
    (e : D.restrictOpen (inf_le_left : U ⊓ V ≤ U) q u - D.restrictOpen inf_le_right q v = c.val)
    (z : D.OpenCycles ⊤ (q+1))
    (hu : D.restrictOpen (le_top : U ≤ ⊤) (q+1) z.val = D.dOpen U q u)
    (hv : D.restrictOpen (le_top : V ≤ ⊤) (q+1) z.val = D.dOpen V q v) :
    D.openBoundary k h q (D.openClass (U ⊓ V) q c) = D.openClass ⊤ (q+1) z := by
  obtain ⟨t,htu,htv,hd⟩ := D.openBoundary_lift k h q c u v e
  have ht : t = z := Subtype.ext (MayerVietoris.eq_of_pair (Coeff X) (D.w (q+1)).term
    h t.val z.val (htu.trans hu.symm) (htv.trans hv.symm))
  exact hd.trans (congrArg _ ht)

end ANNS.ChapterII.LocalDeRham.Diagram
