module

public import Oka.SubspaceCoherent

/-! The common strata of the higher images are analytic spaces, and the simultaneously trivialized restricted modules are coherent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (c : ℂ →+* Coeff S ⊤) {p : Y} {P E K : Set Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b hf hM hc

theorem stratum_analytic (n : ℕ) : LocallyAnalytic B (stratum u M c n) :=
  local_difference (closed_levels u M c a b hf hM hc n)
    (closed_levels u M c a b hf hM hc (n+1)).closed

theorem stratum_atlas (n : ℕ) : Atlas (B.induced (stratum u M c n)) :=
  atlas b (stratum_analytic u M c a b hf hM hc n)

theorem stratum_coherent (n q : ℕ) :
    Coherent (B.induced (stratum u M c n)).R
      (sheaf D c (Parameter.image u M q) (stratum u M c n)) :=
  coherent D c b (stratum_analytic u M c a b hf hM hc n)
    (grauert_on_support u a b hf hM q)

theorem locally_free (n : ℕ) :
    Atlas (B.induced (stratum u M c n)) ∧
      (∀ q, Coherent (B.induced (stratum u M c n)).R
        (sheaf D c (Parameter.image u M q) (stratum u M c n))) ∧
      ∀ p : stratum u M c n, ∃ V : Opens (stratum u M c n), p ∈ V ∧
        ∀ q, ImageRank.TrivialOn
          (sheaf D c (Parameter.image u M q) (stratum u M c n)) V (ranks u M c q p.val) := by
  refine ⟨stratum_atlas u M c a b hf hM hc n,stratum_coherent u M c a b hf hM hc n,fun p => ?_⟩
  obtain ⟨U,hp,_,_,k,_⟩ := Restriction.joint u M c a b hf hM hc n p
  exact ⟨cut _ U,hp,k⟩
end Oka.Grauert.Restriction
