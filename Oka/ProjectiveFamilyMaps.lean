module

public import Oka.ProjectiveFamilySpace
public import Oka.AmbientManifoldMap

/-! The projection and each slice are holomorphic for the intrinsic structure sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


def firstMap : Map A O fst := by
  have h : ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (Prod.fst : P × ℂ → P) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  exact fromAmbient h

def sliceMap (p : Base) : Map O A (slice p) := by
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (fun x : P => (x,p.val)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  exact fromAmbient h

theorem base_function {D : Opens Base} (s : Coeff B.R D) :
    ∃ w : ℂ → ℂ, ∀ x : D, AnalyticAt ℂ w x.val.val ∧ w x.val.val = B.ev x s := by
  let r (z : ℂ) : Base := ⟨z,trivial⟩
  let w (z : ℂ) := if hz : r z ∈ D then B.ev ⟨r z,hz⟩ s else 0
  have hc : Continuous r := continuous_id.subtype_mk _
  refine ⟨w,fun x => ⟨?_,dite_eq_left (show r x.val.val ∈ D from x.property)⟩⟩
  obtain ⟨F,hF,he⟩ := plane.model.localRep x.val D x.property s
  apply hF.congr
  have ht : Tendsto r (𝓝 x.val.val) (𝓝 x.val) := hc.tendsto _
  filter_upwards [ht.eventually he,ht.eventually (D.isOpen.mem_nhds x.property)] with z hz hy
  dsimp only [w]
  simp only [dite_eq_left (show r z ∈ D from hy)]
  exact (hz hy).symm

def projection : Map A B π := by
  apply Map.ofPull
  intro D s
  obtain ⟨w,hw⟩ := base_function s
  have he : ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (Prod.snd : P × ℂ → ℂ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hh : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun x : P × ℂ => w x.2) (ambientOpen totalOpen (pre π D) : Set (P × ℂ)) := by
    rintro _ ⟨x,hx,rfl⟩
    have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ w x.val.2 :=
      contMDiffAt_iff_contDiffAt.mpr (hw ⟨π x,hx⟩).1.contDiffAt
    exact (ht.comp x.val (he x.val)).contMDiffWithinAt
  exact ⟨sectionOfFunction totalOpen (pre π D) _ hh,fun x => (hw ⟨π x,x.property⟩).2⟩

abbrev family := liftReduced projection

def z (p : Base) : Coeff A.R ⊤ := pull projection.ringMap ⊤ (plane.parameter p)

theorem z_value (p : Base) {U : Opens Total} (x : U) :
    A.ev x (ρ A.R le_top (z p)) = x.val.val.2 - p.val := by
  rw [A.res]
  exact (projection.ev (V := ⊤) (plane.parameter p) ⟨x.val,trivial⟩).trans
    (plane.value p (π x.val))

end Oka.Grauert.ProjectiveFamily
