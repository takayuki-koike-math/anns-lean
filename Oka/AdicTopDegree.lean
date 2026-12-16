module

public import Oka.AdicComparison
public import Oka.PrincipalBoundary

/-! Stalkwise right exactness in the top cohomological degree, with support conditions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk

variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y) {Z : Set X}


/-- Only the next degree for coherent sheaves supported in Z is used. -/
def Upper (Z : Set X) : Prop :=
  ∀ (N : SheafOfModules.{0} R), moduleSupport N ⊆ Z → Coherent R N →
    p ∉ moduleSupport (Parameter.image u N (q+1))

variable (ht : Upper u q p Z)
include ht

theorem top_surjective (e : M ⟶ N) [Epi e] (hZ : moduleSupport M ⊆ Z)
    (hM : Coherent R M) (hN : Coherent R N) : Function.Surjective (pushMap u q c p e) := by
  let C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have he : C.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (kernel.ι e))) (inferInstanceAs (Epi e))
  let L := longExact (direct u.σ) he
  have hs := ht _ ((Principal.support_kernel e).trans hZ) (kernel_coherent _ hM hN)
  intro x
  exact (ComplexStalk.exact c p (L.last q).exact x).mp ((Principal.off_stalk c p hs).elim _ _)

theorem top_principal (hZ : moduleSupport M ⊆ Z) (hM : Coherent R M) (z : Coeff S ⊤)
    (x : E u q c p M) (hx : pushMap u q c p (proj u M z) x = 0) :
    x ∈ (scale D c (Parameter.image u M q) p z).range := by
  obtain ⟨v,hv⟩ := (ComplexStalk.exact c p (Principal.left u M z q).exact x).mp hx
  obtain ⟨w,hw⟩ := top_surjective u q c p ht (Principal.onto T M (pull u.σ ⊤ z))
    hZ hM (Principal.coherent T M _ hM) v
  refine ⟨w,?_⟩
  change pushMap u q c p (Principal.inc T M (pull u.σ ⊤ z)) v = x at hv
  rw [scale,← derived_times,← Principal.onto_inc]
  exact (push_comp u q c p (Principal.onto T M (pull u.σ ⊤ z))
    (Principal.inc T M (pull u.σ ⊤ z)) w).trans (by rw [hw,hv])

theorem top_lift (hZ : moduleSupport M ⊆ Z) (hM : Coherent R M) (l : List (Coeff S ⊤)) :
    Function.Surjective (toCut u q c p M l) :=
  top_surjective u q c p ht (out u M l) hZ hM (coherent T M hM (l.map (pull u.σ ⊤)))
end Oka.Grauert.Adic
