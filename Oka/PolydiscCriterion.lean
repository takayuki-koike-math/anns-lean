module

public import Oka.PolydiscCoordinates
public import Oka.PolydiscReduction

/-! The proper mapping theorem on reduced spaces is equivalent to its polydisc-target case. The sufficient analytic estimate is required only over polydiscs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein Cartan
namespace Poly


/-- The open analytic problem on shrunken covers. This assertion concerns
series of cochains, over smooth polydiscs only. -/
def Normal : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] {E : Functions T} {I : Type} [Fintype I] (r : I → ℝ)
    {u : TopCat.of T ⟶ TopCat.of (polydisc (0 : I → ℂ) r)}
    (v : Map E (manifold (I → ℂ) (polydisc (0 : I → ℂ) r)) u),
    Atlas E → IsProperMap u → ∀ {L : SheafOfModules.{0} E.R}, Coherent E.R L →
    ∀ p, ∃ C : PairCover E u p,
      C.NormalBound (smooth (polydisc (0 : I → ℂ) r)) v L

theorem disc_of_normal (h : Normal) : DiscCase := by
  intro T _ _ _ _ E I _ r u v a hu L hL q
  let _ := (polydisc (0 : I → ℂ) r).isOpen.locallyCompactSpace
  exact of_normal v (atlas _) (smooth _) hL (h r v a hu hL) q
end Poly

/-- Statement of the remaining reduced-space problem, with the two geometric
conditions specified independently of any presentation of a derived image. -/
def ReducedCase : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
    (g : Map A B f), Atlas A → Atlas B → IsProperMap f →
    ∀ {M : SheafOfModules.{0} A.R}, Coherent A.R M →
      ∀ q : ℕ, Coherent B.R (((direct g.ringMap).rightDerived q).obj M)

theorem reduced_iff_polydisc : ReducedCase ↔ Poly.DiscCase := by
  constructor
  · intro h T _ _ _ _ E I _ r u v a hu L hL q
    let _ := (polydisc (0 : I → ℂ) r).isOpen.locallyCompactSpace
    exact h v a (Poly.atlas _) hu hL q
  · intro h X Y _ _ _ _ _ _ _ _ A B f g a b hf M hM q
    exact proper_of_polydisc g a b hf hM h q

theorem reduced_of_normal (h : Poly.Normal) : ReducedCase :=
  reduced_iff_polydisc.mpr (Poly.disc_of_normal h)

end Oka.Grauert
