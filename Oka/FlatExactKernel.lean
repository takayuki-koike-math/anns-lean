module

public import Oka.FlatExactEpi

/-! Lifting a cochain killed by a map to cochains in its kernel. -/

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

theorem GoodCover.kernel_exact (a : M ⟶ N) (hM : Coherent R M) (hN : Coherent R N)
    (j : ℕ) :
    Function.Exact (push u c Ω l p (kernel.ι a) j) (push u c Ω l p a j) := by
  have := epi_imageFactor a
  have h := r.short u c p b (epi_sequence (imageFactor a))
    (kernel_coherent _ hM (coherentImage_coherent a hM hN)) j
  have e := r.image u p c b a hM hN j
  have k : kernel.ι (imageFactor a) ≫ a = 0 := by
    exact (congrArg (fun t => kernel.ι (imageFactor a) ≫ t) (imageFactor_inclusion a).symm).trans
      (by rw [← Category.assoc,kernel.condition,zero_comp])
  intro x
  constructor
  · intro hx
    have t : push u c Ω l p (imageFactor a) j x = 0 := by
      apply e.inj
      rw [map_zero,push_comp,imageFactor_inclusion,hx]
    obtain ⟨y,rfl⟩ := (h.exact x).mp t
    exact ⟨push u c Ω l p (kernel.lift a _ k) j y,by rw [push_comp,kernel.lift_ι]⟩
  · rintro ⟨y,rfl⟩
    rw [push_comp,kernel.condition]
    exact (termValues u Ω l p c j).zero y

theorem GoodCover.short_coker (a : M ⟶ N) (hM : Coherent R M) (hN : Coherent R N)
    (j : ℕ) :
    Function.Surjective (push u c Ω l p (cokernel.π a) j) :=
  (r.image u p c b a hM hN j).onto
end Oka.Grauert.Perfect
