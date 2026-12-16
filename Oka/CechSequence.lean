module

public import Oka.CechComplex

/-! A short exact sequence on coefficients yields a short exact sequence of Čech complexes over the base when the first coefficient has acyclic intersections locally. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CoverComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


open Cech
variable (Ω : I → Opens X) (l : List I)
def arrow (a : M ⟶ N) (n : ℕ) : sheaf σ M Ω l n ⟶ sheaf σ N Ω l n where
  val := {
    app := fun V => ModuleCat.ofHom
      (X := object σ M Ω l n V.unop)
      (Y := object σ N Ω l n V.unop)
      { toFun := act a
        map_add' := fun x y => funext fun t => map_add (action a _) (x t) (y t)
        map_smul' := fun b x => act_mul a (pull σ V.unop b) x }
    naturality := by
      intro V W i
      ext x
      exact act_res a le_rfl (pre_le f i.unop.le) x }


def component (a : M ⟶ N) : ∀ n, item σ M Ω l n ⟶ item σ N Ω l n
  | 0 => 0
  | n+1 => arrow σ Ω l a (n+1)

def send (a : M ⟶ N) : complex σ M Ω l ⟶ complex σ N Ω l where
  f := component σ Ω l a
  comm' := by
    rintro i j (rfl : i + 1 = j)
    simp only [complex,CochainComplex.of,CochainComplex.of_d]
    cases i with
    | zero => simp [d,component]
    | succ n =>
      ext V x
      exact δ_act (l := l) (Ω := Ω) (U := pre f V.unop) (n := n+1) a x

def sequence (C : ShortComplex (SheafOfModules.{0} R)) :=
  ShortComplex.mk (send σ Ω l C.f) (send σ Ω l C.g) (by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | zero => exact zero_comp
    | succ n =>
      ext V x
      exact funext fun t => action_null C.zero
        ((show Co C.X₁ Ω (pre f V.unop) l (n+1) from x) t))

variable {Ω l}
variable {C : ShortComplex (SheafOfModules.{0} R)}

theorem leftLift (e : C.ShortExact) {x : Sec C.X₂ U} (h : action C.g U x = 0) :
    ∃ t, action C.f U t = x := by
  let S := C.map (SheafOfModules.toSheaf R)
  have hs := under_exact e
  exact TopCat.Sheaf.sections_exact_of_left_exact (X := TopCat.of X) (U := U) (S := S)
    hs.exact hs.mono_f (show Cartan.ASec S.X₂ U from x) h

theorem liftSections (e : C.ShortExact) (h : Acyclic C.X₁ U) :
    Function.Surjective (action C.g U) := by
  have h' := Cartan.lift_of_vanish (Stein.Open.shortExact U (under_exact e)) (h 1 (by decide))
  change Function.Surjective (action C.g (Stein.Open.up U ⊤)) at h'
  rwa [show Stein.Open.up U ⊤ = U from le_antisymm (Stein.Open.up_le U)
    (Stein.Open.up_top U)] at h'

theorem shortExact (e : C.ShortExact)
    (h : ∀ (D : Opens Y) (p : Y), p ∈ D →
      ∃ V : Opens Y, V ≤ D ∧ p ∈ V ∧ Leray C.X₁ Ω (pre f V) l) :
    (sequence σ Ω l C).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  cases i with
  | zero =>
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero (SheafOfModules.{0} S)))
      ⟨fun _ _ _ => (isZero_zero (SheafOfModules.{0} S)).eq_of_tgt _ _⟩
      ⟨fun _ _ _ => (isZero_zero (SheafOfModules.{0} S)).eq_of_src _ _⟩
  | succ n =>
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · apply (Transfer.exact_iff _).mpr
      intro V x hx p hp
      let s : Co C.X₂ Ω (pre f V) l (n+1) := x
      choose t ht using fun j => leftLift e (x := s j) (congrFun hx j)
      exact ⟨V,le_rfl,hp,t,(funext ht).trans (rst_id (sheaf σ C.X₂ Ω l (n+1)) x).symm⟩
    · change Mono (arrow σ Ω l C.f (n+1))
      constructor
      intro M a b hab
      ext V x
      have he := congrArg (fun t => action t V.unop x) hab
      exact funext fun j => Cech.inj e.mono_f _ (congrFun he j)
    · change Epi (arrow σ Ω l C.g (n+1))
      apply epi_of_lifts
      intro D s p hp
      obtain ⟨V,i,hv,hl⟩ := h D p hp
      let x : Co C.X₃ Ω (pre f V) l (n+1) := rst (sheaf σ C.X₃ Ω l _) i s
      choose t ht using fun j => liftSections e (hl j) (x j)
      exact ⟨V,i,hv,t,funext ht⟩

end Oka.Grauert.CoverComplex
