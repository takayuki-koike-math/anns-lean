module

public import Oka.EvaluatedIso
public import Oka.GrauertDegreeZero

/-! For a sheaf of commutative rings a module isomorphism with the unit forces the canonical ring map to be an isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x y : X}
variable {U W : Opens X} {V D : Opens Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {σ : S ⟶ direct R f}
variable {e : Evaluated R} {b : Evaluated S}
variable {Z : Type} [TopologicalSpace Z] {H : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {c : Evaluated H}
variable {u : H ⟶ direct (direct R f) k}

open SiteSections

def unitMap (σ : S ⟶ direct R f) :
    SheafOfModules.unit S ⟶ push σ (SheafOfModules.unit R) where
  val := {
    app := fun V => ModuleCat.ofHom (X := (SheafOfModules.unit S).val.obj V)
      (Y := (push σ (SheafOfModules.unit R)).val.obj V)
      { toFun := pull σ V.unop
        map_add' := map_add _
        map_smul' := fun a b => map_mul (pull σ V.unop) a b }
    naturality := by
      intro V W i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact (pull_res σ i.unop.le s).symm }

theorem unit_iso (h : IsIso σ) : IsIso (unitMap σ) := by
  have b := (iso_iff σ).mp h
  have : Mono (unitMap σ) := by
    constructor
    intro M a b' e
    ext U x
    exact (b U.unop).injective (a₁ := action a U.unop x) (a₂ := action b' U.unop x)
      (congrArg (fun d => action d U.unop x) e)
  have : Epi (unitMap σ) := by
    apply epi_of_lifts
    intro U s y hy
    obtain ⟨a,t⟩ := (b U).surjective s
    exact ⟨U,le_rfl,hy,a,t.trans (rst_id _ _).symm⟩
  exact isIso_of_mono_of_epi _

theorem rank_one {A B : Type} [Ring A] [Ring B] (comm : ∀ a b : B, a * b = b * a)
    (φ : A →+* B) (ψ : A → B) (h : Function.Bijective ψ)
    (l : ∀ a, ψ a = φ a * ψ 1) : Function.Bijective φ := by
  obtain ⟨t,e⟩ := h.surjective 1
  have r : ψ 1 * φ t = 1 := (comm _ _).trans ((l t).symm.trans e)
  refine ⟨fun a b k => h.injective ((l a).trans ((congrArg (· * ψ 1) k).trans (l b).symm)),?_⟩
  intro b
  obtain ⟨a,d⟩ := h.surjective (b * ψ 1)
  refine ⟨a,?_⟩
  calc
    φ a = φ a * (ψ 1 * φ t) := by rw [r,mul_one]
    _ = b * (ψ 1 * φ t) := by rw [← mul_assoc,← l,d,mul_assoc]
    _ = b := by rw [r,mul_one]

theorem iso_of_unit (c : ∀ {P} (a b : Coeff R P), a * b = b * a)
    (i : SheafOfModules.unit S ≅ push σ (SheafOfModules.unit R)) : IsIso σ := by
  apply (iso_iff σ).mpr
  intro V
  let ψ : Coeff S V → Coeff R (pre f V) := action i.hom V
  have d : Function.Bijective ψ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨action i.inv V,?_,?_⟩
    · intro x
      exact congrArg (fun l => action l V x) i.hom_inv_id
    · intro x
      exact congrArg (fun l => action l V x) i.inv_hom_id
  apply rank_one c (pull σ V) ψ d
  intro a
  have t := (action i.hom V).map_smul a (1 : Coeff S V)
  exact (congrArg ψ (mul_one a).symm).trans t
end Oka.Grauert.Evaluated
