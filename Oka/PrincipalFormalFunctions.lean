module

public import Oka.PrincipalProKernel
public import Oka.PrincipalProCokernel
public import Oka.GrauertProperSupport

/-! Principal formal functions for all coherent modules proper over their support, with no regularity hypothesis on the parameter. -/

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
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)


omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
include a hf hM in
theorem kernel_bound :
    ∃ k : ℕ, ∀ q : ℕ,
      Tower.ProKernel (adicMap u M z q c p) (reductions D c (Parameter.image u M q) p z) k := by
  obtain ⟨k,hk⟩ := onto_eventually u M z c p a hf hM
  exact ⟨k,fun q => pro_kernel u M z q c p hk⟩

include a b hf hM

theorem stabilized_range :
    ∃ k : ℕ, ∀ n : ℕ,
      (images u M z q c p k n).range = (adicMap u M z q c p n).range := by
  obtain ⟨l,hl⟩ := onto_eventually u M z c p a hf hM
  have e := coherent T M (pull u.σ ⊤ (z^l)) hM
  have hs : ProperSupport f (power u M (z^l)) := hf.mono (support T M _)
  exact pro_cokernel u M z q c p hl b (grauert_on_support u a b hs e (q+1)).1

/-- Formal functions for any one global section. It may vanish on whole
components, be nilpotent, or act with torsion on the given module. -/
theorem formal_functions : Function.Bijective (formalMap u M z q c p) := by
  obtain ⟨k,hk⟩ := kernel_bound u M z c p a hf hM
  apply Tower.pro_bijective _ _ (reductions_commute u M z q c p) (hk q)
  intro y n
  obtain ⟨l,hl⟩ := stabilized_range u M z q c p a b hf hM
  change y.val n ∈ (adicMap u M z q c p n).range
  rw [← hl n]
  exact ⟨y.val (l+n),y.property l n⟩

def completionEquiv :
    completion D c (Parameter.image u M q) p z ≃ₗ[ℂ] formalImages u M z q c p :=
  LinearEquiv.ofBijective (formalMap u M z q c p)
    (formal_functions u M z q c p a b hf hM)

theorem completionEquiv_apply (x : completion D c (Parameter.image u M q) p z) (n : ℕ) :
    (completionEquiv u M z q c p a b hf hM x).val n = adicMap u M z q c p n (x.val n) :=
  rfl

end Oka.Grauert.Principal
