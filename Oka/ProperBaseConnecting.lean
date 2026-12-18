module

public import Oka.ProperBaseNatural
public import Oka.DerivedNaturality

/-! Stalk boundary maps, exactness, functoriality and surjectivity after an embedding into an injective module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

variable {C D : ShortComplex (SheafOfModules.{0} R)}
variable (e : C.ShortExact) (k : D.ShortExact) (q : ℕ)

abbrev boundary : source σ c p C.X₃ q →ₗ[ℂ] source σ c p C.X₁ (q+1) :=
  morph c p ((Horseshoe.longExact (direct σ) e).connecting q)

theorem boundary_exact (x : source σ c p C.X₃ q) :
    boundary σ c p e q x = 0 ↔ ∃ y, leftMap σ c p C.g q y = x :=
  ComplexStalk.exact c p ((Horseshoe.longExact (direct σ) e).last q).exact x

theorem boundary_natural (a : C ⟶ D) (x : source σ c p C.X₃ q) :
    leftMap σ c p a.τ₁ (q+1) (boundary σ c p e q x) =
      boundary σ c p k q (leftMap σ c p a.τ₃ q x) := by
  have t := Horseshoe.longExact_natural a (direct σ) e k q
  exact (ComplexStalk.comp c _ _ x).symm.trans
    ((congrArg (fun u => morph c p u x) t).trans (ComplexStalk.comp c _ _ x))

theorem boundary_onto [Injective C.X₂] :
    Function.Surjective (boundary σ c p e q) := by
  have hz := (direct σ).isZero_rightDerived_obj_injective_succ q C.X₂
  have : Epi ((Horseshoe.longExact (direct σ) e).connecting q) :=
    ((Horseshoe.longExact (direct σ) e).first q).exact.epi_f (hz.eq_of_tgt _ _)
  exact ComplexStalk.onto c p _
end Oka.Grauert.ProperBase
