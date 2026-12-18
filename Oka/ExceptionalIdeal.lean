module

public import Oka.ExceptionalAnnihilator

/-! An ideal vanishing along the finite support annihilates cohomology to an explicit power. No finite generation of the global ideal is assumed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

open StalkRing

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem local_power (D : Thickening S B) (p : Y) (J : Ideal (Coeff S ⊤))
    (h : ∀ s ∈ J, Parameter.value D s p = 0) {n : ℕ} {t : Coeff S ⊤}
    (ht : t ∈ J ^ n) : StalkRing.global S p t ∈ maximal D p ^ n := by
  let _ := Adic.ring D
  let _ := StalkRing.ring D p
  have he : J.map (StalkRing.global S p) ≤ maximal D p := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    exact (mem_maximal D _).mpr ((eval_germ D _ s).trans (h s hs))
  have e := Ideal.mem_map_of_mem (StalkRing.global S p) ht
  rw [Ideal.map_pow] at e
  exact Ideal.pow_right_mono he n e

include a b H hf hM hc

theorem annihilate_ideal (he : (moduleSupport (Parameter.image u M q)).Finite)
    (J : Ideal (Coeff S ⊤)) {n : ℕ} (hn : hdim u q c M ≤ n) :
    (∀ s ∈ J, ∀ p ∈ moduleSupport (Parameter.image u M q), Parameter.value D s p = 0) ↔
    (∀ t ∈ J ^ n, Kills u q M t) := by
  constructor
  · intro h t ht
    apply kills_of_order u q c a b H hf hM hc Subset.rfl
      (Leray.isolated_of he.isClosed he.isDiscrete)
    intro p hp
    apply Ideal.pow_le_pow_right ((length_le u q c a b H hf hM hc Subset.rfl he ⟨p,hp⟩).trans hn)
    exact local_power D p J (fun s hs => h s hs p hp) ht
  · intro h s hs
    have hfin := (Leray.finite_iff q u a b H hf hM c hc).mpr he
    exact (radical u q c a b H hf hM hc hfin s).mp ⟨n,h _ (Ideal.pow_mem_pow hs n)⟩
end Oka.Grauert.Exceptional
