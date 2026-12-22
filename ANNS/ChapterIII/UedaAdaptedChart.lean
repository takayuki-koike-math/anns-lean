module

public import ANNS.ChapterIII.PoleCurveMetric
public import ANNS.ChapterIII.UedaUniformSign

/-! # ANNS V.4.6. The plane chart associated to each adapted window -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

/-- The ambient space has one tangential and one transverse coordinate. -/
def splitPlane : H (1+1) ≃L[ℂ] ℂ × ℂ :=
  (Slice.blocks 1 1).trans (coordOne.prodCongr coordOne)

def adapted (P : Patches A S J 1) (i : J) : OpenPartialHomeomorph X (ℂ × ℂ) :=
  (P.frame i).e.trans splitPlane.toHomeomorph.toOpenPartialHomeomorph

theorem adapted_mem : x ∈ (adapted P i).source ↔ x ∈ (P.frame i).e.source :=
  ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩

theorem admitted (hi : z ∈ P.U i) : z.val ∈ (adapted P i).source :=
  adapted_mem.mpr (P.inside i hi)

theorem adapted_z (P : Patches A S J 1) (i : J) (x : X) :
    (adapted P i x).1 = DerivativeCover.zcoord ((P.frame i).e x) := rfl

theorem adapted_w (P : Patches A S J 1) (i : J) (x : X) :
    (adapted P i x).2 = P.w i x := rfl

theorem adapted_axis (P : Patches A S J 1) (i : J) (z : S) :
    (adapted P i z.val).1 = tangentChart P i z := rfl

theorem adapted_zero (hi : z ∈ P.U i) :
    (adapted P i z.val).2 = 0 := P.zero hi

theorem adapted_locus (hx : x ∈ (adapted P i).source) : x ∈ S ↔ (adapted P i x).2 = 0 := by
  rw [(P.frame i).locus x (adapted_mem.mp hx)]
  exact ⟨fun h => congrFun h 0,fun h => funext fun a => by
    rw [Subsingleton.elim a (0 : Fin 1)]
    exact h⟩

theorem adapted_eq (hi : z ∈ P.U i) :
    adapted P i z.val = (tangentChart P i z,0) :=
  Prod.ext (adapted_axis P i z) (adapted_zero hi)

theorem pull_w (hx : x ∈ (adapted P i).source) :
    P.w i ∘ (adapted P i).symm =ᶠ[𝓝 (adapted P i x)] Prod.snd := by
  let e := adapted P i
  filter_upwards [e.open_target.eventually_mem (e.map_source hx)] with y hy
  exact congrArg Prod.snd (e.right_inv hy)

theorem pull_smooth {f : X → ℂ} (hx : x ∈ (adapted P i).source)
    (hf : Nice A f x) :
    ContDiffAt ℝ ∞ (f ∘ (adapted P i).symm) (adapted P i x) := by
  have h : ContDiffAt ℝ ∞ (f ∘ (P.frame i).e.symm) ((P.frame i).e x) :=
    hf _ (P.frame i).admitted (adapted_mem.mp hx)
  have hf' : ContDiffAt ℝ ∞ splitPlane.symm (adapted P i x) :=
    (splitPlane.symm.analyticAt _).contDiffAt.restrict_scalars ℝ
  rw [← splitPlane.symm_apply_apply ((P.frame i).e x)] at h
  exact h.comp _ hf'

theorem pull_good {f : X → ℂ} (hx : x ∈ (adapted P i).source)
    (hf : A.Good f x) :
    AnalyticAt ℂ (f ∘ (adapted P i).symm) (adapted P i x) := by
  have h : AnalyticAt ℂ (f ∘ (P.frame i).e.symm) ((P.frame i).e x) :=
    (good_iff (P.frame i).admitted (adapted_mem.mp hx)).mp hf
  exact h.comp_of_eq (splitPlane.symm.analyticAt _) (splitPlane.symm_apply_apply _)

theorem pull_real {f : X → ℝ} (hx : x ∈ (adapted P i).source)
    (hf : A.RealCAt ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ (adapted P i).symm) (adapted P i x) := by
  have h : ContDiffAt ℝ ∞ (f ∘ (P.frame i).e.symm) ((P.frame i).e x) :=
    (realC_iff (P.frame i).admitted (adapted_mem.mp hx)).mp hf
  have hf' : ContDiffAt ℝ ∞ splitPlane.symm (adapted P i x) :=
    (splitPlane.symm.analyticAt _).contDiffAt.restrict_scalars ℝ
  rw [← splitPlane.symm_apply_apply ((P.frame i).e x)] at h
  exact h.comp _ hf'

end ANNS.ChapterIII.UedaLevi
