module

public import Oka.SaturationDimension

/-! Transport of finite generation and countable generation along the base-linear Leray comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

variable (P : Classes u q M)

def CountableClasses : Prop :=
  let _ := over u q M
  ∃ G : Set ((under M).H q), G.Countable ∧ Submodule.span (Coeff S ⊤) G = P

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

include a b H hf hM

theorem countable_onBase : CountableClasses u q P ↔ CountablyGenerated (onBase u q P) := by
  let _ := over u q M
  let e := leray u q a b H hf hM
  have i : Function.Injective (edge u q M) := e.injective
  constructor
  · rintro ⟨G,l,r⟩
    refine ⟨edge u q M '' G,l.image _,?_⟩
    rw [← Submodule.map_span,r]
  rintro ⟨G,l,r⟩
  refine ⟨e.symm '' G,l.image _,Submodule.map_injective_of_injective i ?_⟩
  rw [Submodule.map_span,image_image]
  have k : (fun z => edge u q M (e.symm z)) = id := funext fun z => e.apply_symm_apply z
  rw [k,image_id]
  exact r

theorem finite_onBase :
    let _ := over u q M
    (onBase u q P).FG ↔ P.FG := by
  let _ := over u q M
  exact Submodule.fg_map_iff (edge u q M) (leray u q a b H hf hM).injective

theorem realize (Q : Submodule (Coeff S ⊤) (Sec (Parameter.image u M q) ⊤)) :
    ∃ P : Classes u q M, onBase u q P = Q := by
  let _ := over u q M
  have h : Function.Surjective (edge u q M) := (leray u q a b H hf hM).surjective
  exact ⟨_,Submodule.map_comap_eq_of_surjective h Q⟩
end Oka.Grauert.Saturation
