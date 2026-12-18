module

public import Oka.FormalLifting
public import Oka.StalkBaseDimension

/-! Principal formal functions for a regular parameter. The completion of the stalk maps isomorphically onto the inverse limit of the stalks of the derived images of all infinitesimal quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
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
variable (M) (z : Coeff S ⊤) (q : ℕ)
open ComplexStalk
variable (c : ℂ →+* Coeff S ⊤) (p : Y)


variable (a : Atlas A) (b : Atlas B) (h : Regular u M z)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)

include a b h hf hM in
theorem formal_functions : Function.Bijective (formalMap u M z q c p) :=
  formal_bijective u M z q c p h b (grauert_on_support u a b hf hM (q+1)).1

def completionEquiv :
    completion D c (image u M q) p z ≃ₗ[ℂ] formalImages u M z q c p :=
  LinearEquiv.ofBijective (formalMap u M z q c p)
    (formal_functions u M z q c p a b h hf hM)

theorem completionEquiv_apply (x : completion D c (image u M q) p z) (n : ℕ) :
    (completionEquiv u M z q c p a b h hf hM x).val n = adicMap u M z q c p n (x.val n) :=
  rfl

include a b h hf hM in
theorem stabilized_range :
    ∃ k : ℕ, ∀ n : ℕ,
      (images u M z q c p k n).range = (adicMap u M z q c p n).range := by
  obtain ⟨k,hk⟩ := lift_from_higher u M z q c p h b (grauert_on_support u a b hf hM (q+1)).1
  refine ⟨k,fun n => le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hk n x
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨adicMap u M z q c p (k+n) (Submodule.Quotient.mk x),?_⟩
    rw [compatible,reductions,Submodule.mapQ_apply,LinearMap.id_apply]

end Oka.Grauert.Parameter
