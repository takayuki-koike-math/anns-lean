module

public import Oka.ComplexStalk

/-! Exactness of the complex stalk and its identification with global sections on point-supported sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ComplexStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I : Type}
variable (c : ℂ →+* Coeff S ⊤) {M N F : SheafOfModules.{0} S}


theorem injective (e : M ⟶ N) [Mono e] (p : Y) : Function.Injective (morph c p e) := by
  intro x y eq
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,t,rfl⟩ := repr y hu
  rw [morph_germ,morph_germ] at eq
  obtain ⟨W,hw,j,k,he⟩ := common eq
  rw [← action_res,← action_res] at he
  rw [← at_res c j hw,← at_res c k hw t,Cech.inj (inferInstanceAs (Mono e)) _ he]

theorem exact (p : Y) {C : ShortComplex (SheafOfModules.{0} S)} (h : C.Exact) :
    Function.Exact (morph c p C.f) (morph c p C.g) := by
  intro x
  constructor
  · intro hx
    obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [morph_germ] at hx
    obtain ⟨W,hw,k,he⟩ := vanishes hx
    rw [← action_res] at he
    obtain ⟨V,i,hv,y,hy⟩ := (Transfer.exact_iff C).mp h _ _ he p hw
    exact ⟨germ c _ hv y,by rw [morph_germ,hy,at_res,at_res]⟩
  · rintro ⟨y,rfl⟩
    exact zero_morph c C.zero y

theorem short (p : Y) {C : ShortComplex (SheafOfModules.{0} S)} (h : C.ShortExact) :
    ShortLinear (morph c p C.f) (morph c p C.g) :=
  let _ := h.mono_f
  let _ := h.epi_g
  ⟨injective c _ _,exact c p h.exact,onto c _ _⟩

open Serre

def globalMap (p : Y) (M : SheafOfModules.{0} S) :
    let _ := sectionsModule c M
    Sec M ⊤ →ₗ[ℂ] G c M p :=
  let _ := sectionsModule c M
  { toFun := germ c M (show p ∈ (⊤ : Opens Y) from trivial)
    map_add' := at_add c _
    map_smul' := fun a x => by
      have e := at_scale c (M := M) (show p ∈ (⊤ : Opens Y) from trivial) a x
      rw [Transfer.ρ_id] at e
      exact e }

theorem global_bijective (h : PointSupported p M) :
    let _ := sectionsModule c M
    Function.Bijective (globalMap c p M) := by
  let _ := sectionsModule c M
  constructor
  · intro x y e
    obtain ⟨V,hv,i,j,he⟩ := common (M := M) (c := c)
      (h := show p ∈ (⊤ : Opens Y) from trivial) (k := trivial) (x := x) (y := y) e
    exact (h.carries hv).sec_injective i he
  · intro x
    obtain ⟨V,i,hv,y,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨z,rfl⟩ := (h.carries hv).sec_onto i y
    exact ⟨z,(at_res c i hv z).symm⟩

def sectionsEquiv (h : PointSupported p M) :
    let _ := sectionsModule c M
    Sec M ⊤ ≃ₗ[ℂ] G c M p :=
  let _ := sectionsModule c M
  LinearEquiv.ofBijective (globalMap c p M) (global_bijective c h)

end Oka.Grauert.ComplexStalk
