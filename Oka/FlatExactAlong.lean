module

public import Oka.FlatExactKernel

/-! A sequence of coherent sheaves exact only along the chosen fibre is exact on relative cochain stalks there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}
variable (p) (r : GoodCover R B f Ω l) (b : Atlas B)
variable [T2Space Y] [LocallyCompactSpace Y]
include r b

theorem GoodCover.onto_along (a : M ⟶ N) (hM : Coherent R M) (hN : Coherent R N)
    (hf : ProperSupport f N)
    (t : ∀ x, f x = p → Function.Surjective (morph d x a))
    (j : ℕ) : Function.Surjective (push u c Ω l p a j) := by
  have hp : p ∉ f '' moduleSupport (cokernel a) := by
    rintro ⟨x,hx,hp⟩
    refine off_of_subsingleton d (cokernel_coherent a hM.1 hN).1 ?_ hx
    have h (v : G d (cokernel a) x) : v = 0 := by
      obtain ⟨y,rfl⟩ := ComplexStalk.onto d x (cokernel.π a) v
      obtain ⟨z,rfl⟩ := t x hp y
      exact ComplexStalk.zero_morph d (cokernel.condition a) z
    exact ⟨fun v w => (h v).trans (h w).symm⟩
  have e := terms_off u c Ω l p (hf.mono (epi_support _ (cokernel.π a))) hp j
  exact fun x => (r.coker_exact u p c b a hM hN j x).mp (e.elim _ _)

theorem GoodCover.exact_along {a : M ⟶ N} {w : N ⟶ L} (h : a ≫ w = 0)
    (hM : Coherent R M) (hN : Coherent R N) (hL : Coherent R L)
    (hf : ProperSupport f N)
    (t : ∀ x, f x = p → Function.Exact (morph d x a) (morph d x w))
    (j : ℕ) : Function.Exact (push u c Ω l p a j) (push u c Ω l p w j) := by
  have s : ∀ x, f x = p → Function.Surjective (morph d x (kernel.lift w a h)) := by
    intro x hx y
    obtain ⟨z,hz⟩ := (t x hx (morph d x (kernel.ι w) y)).mp
      (ComplexStalk.zero_morph d (kernel.condition w) y)
    refine ⟨z,ComplexStalk.injective d (kernel.ι w) x ?_⟩
    rw [← ComplexStalk.comp,kernel.lift_ι,hz]
  have e := r.onto_along u p c d b _ hM (kernel_coherent w hN hL)
    (hf.mono (Principal.support_kernel w)) s j
  refine (termValues u Ω l p c j).exact_of_solve h ?_
  intro y hy
  obtain ⟨z,rfl⟩ := (r.kernel_exact u p c b w hN hL j y).mp hy
  obtain ⟨x,rfl⟩ := e z
  exact ⟨x,by rw [push_comp,kernel.lift_ι]; rfl⟩
end Oka.Grauert.Perfect
