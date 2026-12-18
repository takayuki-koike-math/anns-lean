module

public import Oka.LocalDimensionFibreModule
public import Oka.LocalDimensionAmbient

/-! Dimensions of stalks and their fibre modules as functions on the full space, including the value bottom off the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}
variable {P Q : IdealFamily.Ideals R} {c : ℂ →+* Coeff R ⊤}

def stalkDim (T : Thickening R A) (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R)
    (x : X) : WithBot ℕ∞ :=
  let _ := StalkRing.ring T x
  let _ := StalkModule.structureAt c M x
  Module.supportDim (stalk R x) (ComplexStalk.G c M x)

def fibreDim (u : Layers.Lift T H g) (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R)
    (x : X) : WithBot ℕ∞ :=
  let _ := StalkRing.ring T x
  let _ := StalkModule.structureAt c M x
  Module.supportDim (stalk R x) (ComplexStalk.G c M x ⧸
    ((maximal H (f x)).map (pullAt u x) • ⊤ : Submodule (stalk R x) (ComplexStalk.G c M x)))

variable (T : Thickening R A) (c : ℂ →+* Coeff R ⊤)

theorem stalkDim_eq (a : Atlas A) (m : Coherent R M) (x : X) :
    stalkDim T c M x = localDim A (moduleSupport M) x :=
  (module_dim T a c m x).symm

theorem stalkDim_off (hx : x ∉ moduleSupport M) : stalkDim T c M x = ⊥ := by
  let _ := StalkRing.ring T x
  let _ := StalkModule.structureAt c M x
  let _ := Principal.off_stalk c x hx
  exact Module.supportDim_eq_bot_of_subsingleton (stalk R x) (ComplexStalk.G c M x)

theorem stalkDim_ne_bot (a : Atlas A) (m : Coherent R M) :
    stalkDim T c M x ≠ ⊥ ↔ x ∈ moduleSupport M := by
  refine ⟨fun t => Classical.byContradiction fun hx => t (stalkDim_off T c hx),fun hx => ?_⟩
  obtain ⟨d,e⟩ := localDim_finite a hx
  rw [stalkDim_eq T c a m,e]
  exact (WithBot.bot_lt_coe _).ne'

variable {T}

theorem fibreDim_eq (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)
    (m : Coherent R M) (x : X) :
    fibreDim u c M x = localDim A (moduleSupport M ∩ Fiber f (f x)) x :=
  (fibre_module_dim u a b c m x).symm

theorem fibreDim_le (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)
    (m : Coherent R M) (x : X) : fibreDim u c M x ≤ stalkDim T c M x := by
  rw [fibreDim_eq c u a b m,stalkDim_eq T c a m]
  exact localDim_mono A (Eventually.of_forall fun _ t => t.1)
end Oka.Grauert.LocalDimension
