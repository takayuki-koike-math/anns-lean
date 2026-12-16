module

public import Oka.CoherentMaps
public import Oka.ConstantCoherence

/-! Quotients and annihilators by a list of functions in the category of sheaves of modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R}
variable {F : SheafOfModules.{0} B.R}


theorem Atlas.inverse (b : Atlas B) (x : Y) (z : B.Global) (h : B.val z x ≠ 0) :
    ∃ (W : Opens Y), x ∈ W ∧ ∃ d, d * ρ B.R (le_top (a := W)) z = 1 := by
  obtain ⟨U,_,hx,he⟩ := b x ⊤ trivial
  let p : U := ⟨x,hx⟩
  let a : (onOpen B U).Global := ρ B.R le_top z
  have hn : (onOpen B U).ev (U := ⊤) ⟨p,trivial⟩ a ≠ 0 := by
    change B.ev _ (ρ B.R le_top z) ≠ 0
    rw [B.res]
    exact h
  obtain ⟨V,i,hv,d,hd⟩ := local_inverse he (show p ∈ (⊤ : Opens U) from trivial) a hn
  refine ⟨Open.up U V,(Open.up_mem U p).mpr hv,d,?_⟩
  change (show Coeff B.R (Open.up U V) from d) *
    ρ B.R (Open.up_mono U i) (ρ B.R le_top z) = 1 at hd
  rwa [Transfer.rr] at hd

namespace Cuts
def multiply (F : SheafOfModules.{0} B.R) (z : B.Global) : F ⟶ F where
  val := {
    app U := ModuleCat.ofHom (X := F.val.obj U) (Y := F.val.obj U)
      { toFun x := ρ B.R (le_top (a := U.unop)) z • x
        map_add' _ _ := smul_add _ _ _
        map_smul' a x := by
          change ρ B.R (le_top (a := U.unop)) z • (a • x) = a • (ρ B.R (le_top (a := U.unop)) z • x)
          rw [← mul_smul,← mul_smul]
          exact congrArg (· • x) (B.ext fun p => by rw [map_mul,map_mul,mul_comm]) }
    naturality := by
      intro V W i
      ext x
      change ρ B.R (le_top (a := W.unop)) z • rst F i.unop.le x = rst F i.unop.le (ρ B.R (le_top (a := V.unop)) z • x)
      rw [rst_smul,Transfer.rr] }

def quotient (F : SheafOfModules.{0} B.R) (z : B.Global) := cokernel (multiply F z)
def torsion (F : SheafOfModules.{0} B.R) (z : B.Global) := kernel (multiply F z)

theorem quotient_zero (z : B.Global) (x : Sec F U) :
    ρ B.R (le_top (a := U)) z • action (cokernel.π (multiply F z)) U x = 0 := by
  rw [← map_smul]
  exact action_null (cokernel.condition (multiply F z)) x

theorem quotient_off (z : B.Global)
    (e : ZeroOn F U ∨ ∃ d, d * ρ B.R (le_top (a := U)) z = 1) : ZeroOn (quotient F z) U := by
  intro V i s
  choose W k hw x hx using fun p : V =>
    epi_lifts (cokernel.π (multiply F z)) inferInstance V s p p.property
  apply local_eq _ k (fun p hp => ⟨⟨p,hp⟩,hw ⟨p,hp⟩⟩)
  intro p
  rw [rst_zero]
  change rst (cokernel _) _ s = _
  rw [← hx]
  rcases e with he | ⟨d,hd⟩
  · rw [he ((k p).trans i) (x p),map_zero]
  · have h : ρ B.R ((k p).trans i) d * ρ B.R le_top z = 1 := by
      rw [← Transfer.rr ((k p).trans i) (le_top (a := U)),← map_mul,hd,map_one]
    have h' := quotient_zero z (x p)
    exact (one_smul (Coeff B.R (W p)) _).symm.trans (by rw [← h,mul_smul,h',smul_zero])

theorem torsion_off (z : B.Global)
    (e : ZeroOn F U ∨ ∃ d, d * ρ B.R (le_top (a := U)) z = 1) : ZeroOn (torsion F z) U := by
  intro V i s
  apply kernelInclusion_injective (multiply F z) V
  let t := kernelInclusion (multiply F z) V s
  change t = action (kernel.ι _) _ 0
  rw [map_zero]
  rcases e with he | ⟨d,hd⟩
  · exact he i t
  · have h : ρ B.R i d * ρ B.R le_top z = 1 := by
      rw [← Transfer.rr i (le_top (a := U)),← map_mul,hd,map_one]
    have ht : ρ B.R (le_top (a := V)) z • t = 0 := kernelInclusion_condition (multiply F z) V s
    exact (one_smul (Coeff B.R V) t).symm.trans (by rw [← h,mul_smul,ht,smul_zero])

end Cuts

end Oka.Grauert
