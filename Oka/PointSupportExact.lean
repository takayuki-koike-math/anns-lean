module

public import Oka.PointSupportSections
public import Oka.ShortLinear

/-! Complex-linear global sections are exact on sheaves supported at one point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}
open Serre
variable {C : ShortComplex (SheafOfModules.{0} R)}


def sectionMap (c : ℂ →+* Coeff R ⊤) (a : M ⟶ N) :
    let _ := sectionsModule c M
    let _ := sectionsModule c N
    Sec M ⊤ →ₗ[ℂ] Sec N ⊤ :=
  let _ := sectionsModule c M
  let _ := sectionsModule c N
  { (action a ⊤).toAddMonoidHom with map_smul' := fun r x => map_smul (action a ⊤) (c r) x }

theorem PointSupported.exact (c : ℂ →+* Coeff R ⊤)
    (h : C.ShortExact) (a : PointSupported p C.X₁)
    (b : PointSupported p C.X₂) (d : PointSupported p C.X₃) :
    let _ := sectionsModule c C.X₁
    let _ := sectionsModule c C.X₂
    let _ := sectionsModule c C.X₃
    ShortLinear (sectionMap c C.f) (sectionMap c C.g) := by
  let _ := sectionsModule c C.X₁
  let _ := sectionsModule c C.X₂
  let _ := sectionsModule c C.X₃
  refine ⟨Cech.inj h.mono_f ⊤,?_,b.sec_onto d C.g (epi_lifts C.g h.epi_g ⊤)⟩
  intro x
  change action C.g ⊤ x = 0 ↔ ∃ y, action C.f ⊤ y = x
  constructor
  · intro hx
    obtain ⟨W,i,hp,t,ht⟩ := (Transfer.exact_iff C).mp h.exact ⊤ x hx p trivial
    obtain ⟨y,hy⟩ := (a.carries hp).sec_onto i t
    refine ⟨y,(b.carries hp).sec_injective i ?_⟩
    rw [← action_res,hy,ht]
  · rintro ⟨y,rfl⟩
    exact action_null C.zero y

theorem PointSupported.zero_iff (h : PointSupported p M) :
    IsZero M ↔ Subsingleton (Sec M ⊤) := by
  refine ⟨fun e => ?_,h.isZero⟩
  have he (x : Sec M ⊤) : x = 0 := congrArg (fun f : M ⟶ M => action f ⊤ x)
    (e.eq_of_src (𝟙 M) 0)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end Oka.Grauert
