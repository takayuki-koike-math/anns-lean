module

public import Oka.PrincipalUniform
public import Oka.DerivedSequence
public import Oka.FormalSystem
public import Oka.SupportDirect

/-! An epimorphism with kernel supported away from the fibre induces epimorphisms on every derived stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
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
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)


theorem off_stalk {L : SheafOfModules.{0} S} (hp : p ∉ moduleSupport L) :
    Subsingleton (G c L p) := by
  have e (x : G c L p) : x = 0 := by
    obtain ⟨W,i,hw,t,rfl⟩ := ComplexStalk.repr x (show p ∈ offSupport L from hp)
    rw [zero_off L i t,ComplexStalk.at_zero]
  exact ⟨fun x y => (e x).trans (e y).symm⟩

variable {M}

theorem derived_onto (e : M ⟶ N) [Epi e] (h : ProperSupport f (kernel e))
    (hp : p ∉ f '' moduleSupport (kernel e)) :
    Function.Surjective (morph c p (((direct u.σ).rightDerived q).map e)) := by
  let C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have he : C.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (kernel.ι e))) (inferInstanceAs (Epi e))
  let L := longExact (direct u.σ) he
  have hs : p ∉ moduleSupport (Parameter.image u (kernel e) (q+1)) :=
    fun hh => hp (support_direct u.σ h (q+1) hh)
  intro y
  exact (ComplexStalk.exact c p (L.last q).exact y).mp ((off_stalk c p hs).elim _ _)

variable (M) [T2Space Y] [LocallyCompactSpace Y]

def Onto (n : ℕ) : Prop :=
  ∀ (k : ℕ) (w : Coeff S ⊤)
    (e : pull u.σ ⊤ w = pull u.σ ⊤ (z^n) * pull u.σ ⊤ (z^k)) (q : ℕ),
      Function.Surjective (morph c p (((direct u.σ).rightDerived q).map (up T M e)))

theorem onto_eventually (a : Atlas A) (h : ProperSupport f M) (hM : Coherent R M) :
    ∃ n, Onto u M z c p n := by
  obtain ⟨n,hn⟩ := uniform_fibre T M (pull u.σ ⊤ z) hM a h p
  refine ⟨n,fun k w e i => ?_⟩
  have hn' : ∀ e' : pull u.σ ⊤ w = pull u.σ ⊤ (z^n) * pull u.σ ⊤ (z^k),
      p ∉ f '' moduleSupport (kernel (up T M e')) := by
    rw [map_pow,map_pow]
    exact hn k (pull u.σ ⊤ w)
  exact derived_onto u i c p _ (h.mono ((support_kernel _).trans (support T M _))) (hn' e)

end Oka.Grauert.Principal
