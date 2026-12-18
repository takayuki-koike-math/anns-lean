module

public import Oka.FlatExactImage

/-! Stalks of relative Čech cochains preserve epimorphisms and cokernel presentations between coherent sheaves. -/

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

include r b

theorem GoodCover.epi (a : M ⟶ N) [Epi a] (hM : Coherent R M) (hN : Coherent R N)
    (j : ℕ) : Function.Surjective (push u c Ω l p a j) :=
  (r.short u c p b (epi_sequence a) (kernel_coherent a hM hN) j).onto

theorem GoodCover.image (a : M ⟶ N) (hM : Coherent R M) (hN : Coherent R N) (j : ℕ) :
    ShortLinear (push u c Ω l p (imageInclusion a) j) (push u c Ω l p (cokernel.π a) j) :=
  r.short u c p b (epi_sequence (cokernel.π a)) (coherentImage_coherent a hM hN) j

theorem GoodCover.coker_exact (a : M ⟶ N) (hM : Coherent R M) (hN : Coherent R N) (j : ℕ) :
    Function.Exact (push u c Ω l p a j) (push u c Ω l p (cokernel.π a) j) := by
  have := epi_imageFactor a
  have h := r.epi u p c b (imageFactor a) hM (coherentImage_coherent a hM hN) j
  have e := r.image u p c b a hM hN j
  intro x
  refine (e.exact x).trans ⟨?_,?_⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h y
    exact ⟨z,by rw [push_comp,imageFactor_inclusion]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨push u c Ω l p (imageFactor a) j z,by rw [push_comp,imageFactor_inclusion]⟩
end Oka.Grauert.Perfect
