module

public import Oka.RegularParameters
public import Oka.NaturalZeroth
public import Oka.PrincipalFactorization
public import Oka.PrincipalDerivedEpi
public import Oka.ParameterZeroth

/-! Multiplication on direct images via the principal image sheaf. The two exactness tests need the factor map to be invertible only on the given derived stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

open Principal

def FactorIso (z : Coeff S ⊤) : Prop :=
  ∀ i, Function.Bijective (morph c p (coverMap u M z i))

def Resolves (M : SheafOfModules.{0} R) (c : ℂ →+* Coeff S ⊤) (p : Y) :
    List (Coeff S ⊤) → Prop
  | [] => True
  | z :: l => FactorIso u M c p z ∧ Resolves (fibre u M z) c p l

theorem resolves_cons :
    Resolves u M c p (z :: l) ↔ FactorIso u M c p z ∧ Resolves u (fibre u M z) c p l :=
  Iff.rfl

theorem factor_scale (x : E u q c p M) :
    scale D c (Parameter.image u M q) p z x =
      morph c p (includePower u M z q) (morph c p (coverMap u M z q) x) := by
  rw [← ComplexStalk.comp,coverMap,includePower,rmap,
    ← Functor.map_comp,onto_inc,derived_times]

theorem factor_kernel (h : FactorIso u M c p z) (x : E u q c p M) :
    pushMap u q c p (proj u M z) x = 0 ↔
      ∃ y, scale D c (Parameter.image u M q) p z y = x := by
  refine (ComplexStalk.exact c p (Principal.left u M z q).exact x).trans ?_
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨y,rfl⟩ := (h q).2 w
    exact ⟨y,factor_scale u M q c p y⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(factor_scale u M q c p y).symm⟩

theorem factor_onto (h : FactorIso u M c p z) :
    Function.Surjective (pushMap u q c p (proj u M z)) ↔
      Function.Injective (scale D c (Parameter.image u M (q+1)) p z) := by
  have a := ComplexStalk.exact c p (Principal.middle u M z q).exact
  have b := ComplexStalk.exact c p (Principal.right u M z q).exact
  have w := h (q+1)
  rw [injective_iff_map_eq_zero]
  constructor
  · intro e x hx
    rw [factor_scale] at hx
    obtain ⟨y,hy⟩ := (b _).mp hx
    apply w.1
    rw [← hy,map_zero]
    exact (a y).mpr (e y)
  · intro i y
    apply (a _).mp
    obtain ⟨x,hx⟩ := w.2 (morph c p (δ u M z q) y)
    have j := i x ((factor_scale u M _ c p x).trans ((b _).mpr ⟨y,hx.symm⟩))
    exact hx.symm.trans ((congrArg _ j).trans (map_zero _))

theorem factor_zero (h : FactorIso u M c p z) :
    Function.Injective (scale D c (Parameter.image u M 0) p z) := by
  have i : Mono (includePower u M z 0) :=
    Canonical.zeroth_mono _ _ (push_mono u _ inferInstance)
  intro x y e
  rw [factor_scale,factor_scale] at e
  exact (h 0).1 (ComplexStalk.injective c _ p e)
theorem factor_of_regular (h : Regular u M z) : FactorIso u M c p z := by
  have : Mono (Principal.onto T M (pull u.σ ⊤ z)) := by
    have t : Mono (Principal.onto T M (pull u.σ ⊤ z) ≫ inc T M (pull u.σ ⊤ z)) := by
      rw [onto_inc]
      exact h
    exact mono_of_mono _ (inc T M (pull u.σ ⊤ z))
  have := isIso_of_mono_of_epi (Principal.onto T M (pull u.σ ⊤ z))
  intro i
  have : IsIso (coverMap u M z i) := by unfold coverMap; infer_instance
  exact ⟨ComplexStalk.injective c _ p,ComplexStalk.onto c p _⟩

theorem resolves_of_regular (h : RegularOn u M l) : Resolves u M c p l := by
  induction l generalizing M with
  | nil => exact trivial
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (regular_cons u M).mp h
    exact (resolves_cons u M c p).mpr ⟨factor_of_regular u M c p hz,ih _ hl⟩
end Oka.Grauert.RegularSequence
