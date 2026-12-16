module

public import Oka.ParameterSequence
public import Oka.ParameterSupport
public import Oka.GrauertProperSupport

/-! Coherence of the entire base change sequence for proper support, and compact support on the special fibre. -/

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
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)


theorem epi_support (e : M ⟶ N) [Epi e] : moduleSupport N ⊆ moduleSupport M := by
  apply support_le
  intro V i s
  choose W k hw t ht using fun x : V => epi_lifts e inferInstance V s x x.property
  apply local_eq _ k (fun x hx => ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  intro x
  rw [rst_zero,← ht,zero_off M ((k x).trans i) (t x),map_zero]

theorem fibre_support : moduleSupport (fibre u M z) ⊆ moduleSupport M :=
  epi_support M (proj u M z)

include hM in
theorem fibre_coherent : Coherent R (fibre u M z) := cokernel_coherent _ hM.1 hM

include a hf in
theorem compact (hp : ZeroOnlyAt D z p) : IsCompact (moduleSupport (fibre u M z)) :=
  (hf.compact (isCompact_singleton (x := p))).of_isClosed_subset (support_closed _)
    (fun x hx => ⟨fibre_support u M z hx,over z u a hp M x hx⟩)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

include a b hf hM in
theorem coherent_sequence :
    Coherent S (modBy D (image u M q) z) ∧
    Coherent S (image u (fibre u M z) q) ∧
    Coherent S (ann D (image u M (q+1)) z) := by
  have h₀ := grauert_on_support u a b hf hM q
  have h₁ := grauert_on_support u a b hf hM (q+1)
  exact ⟨cokernel_coherent _ h₀.1 h₀,
    grauert_on_support u a b (hf.mono (fibre_support u M z)) (fibre_coherent u M z hM) q,
    kernel_coherent _ h₁ h₁⟩

end Oka.Grauert.Parameter
