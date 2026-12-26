import UedaSupplement

/-!
A supplement to the defining-function conclusion of ANNS IV.8.15.
Run in the pinned project for Koike, *Ueda-type linearization for singular curves*.
The infinite-type hypothesis below uses that paper's formal Picard class.
-/

open scoped Manifold ContDiff
open Set Ueda Ueda.Geometry Ueda.Manuscript

namespace SingularCurveExample

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- The normal sheaf dual to the conormal sheaf of the reduced curve. -/
noncomputable abbrev presentation (C : Set X) (hC : ReducedAnalyticCurve C) :=
  manuscriptNormalModel C hC (surfaceCartanCore_from_anns X).cartier
    (surfaceCartanCore_from_anns X).reduced

/-- For a trivial normal class the map in Theorem 1.1 has multiplicity one.
Its germ generates the full ideal of the curve at each point. -/
theorem definingFunction (C : Set X) (hC : ReducedAnalyticCurve C)
    (hc : IsCompact C) (hk : IsConnected C)
    (hN : letI := (OrdinaryGluing.ordinaryPicardTheory C).group
      Ordinary.manuscriptNormalClass (presentation C hC) = 1)
    (hi : InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier
      (surfaceCartanCore_from_anns X).reduced
      (OrdinaryGluing.ordinaryPicardTheory C) (presentation C hC)) :
    ∃ F : Main.DivisorDiscMap (ℂ × ℂ) X C 1, ∀ p (hp : p ∈ C),
      Ideal.span {(Main.scalarPointGerm F.domain F.isOpen F.toFun F.holomorphic p
        (F.contains hp))} = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
  let _ := (OrdinaryGluing.ordinaryPicardTheory C).group
  let n := Ordinary.manuscriptNormalClass (presentation C hC)
  change n = 1 at hN
  have hu : n ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary := by
    rw [hN]
    exact (OrdinaryGluing.ordinaryPicardTheory C).unitary.one_mem
  have ht : IsOfFinOrder n :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, (pow_one n).trans hN⟩
  have hm : Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C (orderOf n)) :=
    (UedaSupplement.theorem_1_1 C hC hc hk _ (presentation C hC) hu ht).2.1.mp hi
  rw [hN, orderOf_one] at hm
  obtain ⟨F⟩ := hm
  exact ⟨F, fun p hp => (F.multiplicity p hp).trans (pow_one _)⟩

#print axioms SingularCurveExample.definingFunction

end SingularCurveExample
