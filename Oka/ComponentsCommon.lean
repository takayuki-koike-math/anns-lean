module

public import Oka.ComponentsFrames

/-! All ranks constant relative to a subset give frames of all degrees over the same open neighbourhood. Only finitely many nonempty frames are needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Stein.Thickening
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
theorem common (h : ∀ᶠ y in 𝓝 p, y ∈ E → ∀ q, ranks u M c q y = ranks u M c q p) :
    ∃ V : Opens Y, p ∈ V ∧ ∃ m : ℕ, (∀ q ≥ m, ZeroOn (Parameter.image u M q) V) ∧
      ∀ q, AlongFrame D c E (Parameter.image u M q) V (ranks u M c q p) := by
  obtain ⟨W,m,hw,e⟩ := grauert_support_vanishing u a b hf p
  obtain ⟨L,d,o,i⟩ := mem_nhds_iff.mp h
  let U := W ⊓ (⟨L,o⟩ : Opens Y)
  have z (j : Fin m) : ∃ A : Opens Y, p ∈ A ∧
      ∃ s : Fin (ranks u M c j.val p) → Sec (Parameter.image u M j.val) A,
        Generates _ s :=
    LocalRank.minimal D c _ p b hc (grauert_on_support u a b hf hM _).1
  choose A' k s hs using z
  obtain ⟨V,l,hv,r⟩ := refine_all (show p ∈ U from ⟨hw,i⟩) k
  have zero (q : ℕ) (hq : q ≥ m) : ZeroOn (Parameter.image u M q) V :=
    ZeroOn.mono (e (L := M) subset_rfl hM q hq) (l.trans inf_le_left)
  refine ⟨V,hv,m,zero,fun q => ?_⟩
  have v : ∀ y ∈ V, y ∈ E → ranks u M c q y = ranks u M c q p :=
    fun y hy hy' => d (l hy).2 hy' q
  by_cases hq : q < m
  · let j : Fin m := ⟨q,hq⟩
    exact along_frame D b c _ hc (Thickening.Generates.cut (hs j) (r j)) (Fintype.card_fin _) v
  have w : Generates (Parameter.image u M q) (fun i : Empty => (i.elim : Sec _ V)) :=
    (frame_empty _ (zero q (le_of_not_gt hq))).1
  have t : Fintype.card Empty = ranks u M c q p :=
    le_antisymm (by simp) (LocalRank.lower D c _ p b hc w hv)
  exact along_frame D b c _ hc w t v
end Oka.Grauert.Components
