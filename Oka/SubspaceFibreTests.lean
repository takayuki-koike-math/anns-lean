module

public import Oka.SubspaceLeray

/-! The specialization vanishes exactly when the class can be approximated on arbitrary finite sets of infinitesimal fibres over the subset by classes multiplied by global vanishing functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Oka.Grauert.Nullstellensatz Saturation
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {Z E : Set Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (h : AnalyticSubset B E) (hs : Coherent S (SheafOfModules.unit S))

include a b H hf hM h hs

theorem specialize_zero (x : (under M).H q) :
    specialize u q c M E x = 0 ↔
      edge u q M x ∈ saturate (onBase u q (vanishingClasses u q M E)) := by
  rw [onBase_vanishing u q a b H hf hM]
  exact kernel_global D c H h hs (grauert_on_support u a b hf hM q) (edge u q M x)

theorem all_fibres (x : (under M).H q) :
    specialize u q c M E x = 0 ↔
      ∀ Z : Set Y, Z.Finite →
        FibreApprox u q c a b (vanishingClasses u q M E) x Z :=
  (specialize_zero u q c a b H hf hM h hs x).trans
    (Saturation.finite_tests u q c a b H hf hM _ x hs).symm

theorem along_fibres (x : (under M).H q) :
    specialize u q c M E x = 0 ↔
      ∀ Z : Set Y, Z ⊆ E → Z.Finite →
        FibreApprox u q c a b (vanishingClasses u q M E) x Z := by
  constructor
  · exact fun e Z _ => (all_fibres u q c a b H hf hM h hs x).mp e Z
  intro k
  change restrict D c E (edge u q M x) = 0
  apply (restrict_exact D c _).mpr
  intro p
  have z := (fibre_approx u q c a b _ x _ hf hM).mp (k {p.val}
    (singleton_subset_iff.mpr p.property) (finite_singleton _))
  rw [onBase_vanishing u q a b H hf hM] at z
  have t := grauert_on_support u a b hf hM q
  exact (multiples D c H h hs t p.val).le
    (necessary D c _ _ b t z (⟨p.val,rfl⟩ : ({p.val} : Set Y)))
end Oka.Grauert.Restriction
