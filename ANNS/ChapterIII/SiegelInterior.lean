module

public import ANNS.ChapterIII.PerezLinearization
public import ANNSUedaBridge.DynamicsInverseCoordinate

/-!
# From III.3.10 to III.3.26

The two sections put the normalizing coordinate on opposite sides of
the conjugacy equation. Inverting the coordinate identifies their
linearizability conditions without changing the multiplier.
-/

@[expose] public section
open Set Filter
open scoped Topology
open ANNS.ChapterIV.Suspension

namespace ANNS.ChapterIII.Dynamics.Perez

/-- The coordinate in the Schröder equation and the one in (251)
determine each other by local inversion. -/
theorem linearizable_iff_normalized {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    LinearizableAtZero f ↔ ∃ h, Koenigs.Linearizing f (deriv f 0) h := by
  constructor
  · rintro ⟨h, hh, hz, hd, eq⟩
    obtain ⟨b, rfl⟩ := Germ.represents hh hz (hd.trans_ne one_ne_zero)
    have he : Koenigs.Schroeder f (deriv f 0) b := ⟨hd, eq⟩
    exact ⟨_, he.inverse ha h0⟩
  · rintro ⟨h, hh⟩
    obtain ⟨b, hd, eq⟩ := inverse_equation ha h0 hh
    exact ⟨b.e, b.regular _ b.zero, b.fixed, hd, eq⟩

variable {f : OpenPartialHomeomorph ℂ ℂ} {K : Set ℂ} {θ : ℝ}

/-- III.3.26 with exactly the coordinate convention of III.3.10. -/
theorem normalized_iff_interior (hk : SiegelCompactum f K) (hi : Irrational θ)
    (hm : deriv f 0 = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)) :
    (∃ h, Koenigs.Linearizing f (deriv f 0) h) ↔ (0 : ℂ) ∈ interior K :=
  (linearizable_iff_normalized (hk.branches.regular _ hk.zero)
    hk.branches.fixed).symm.trans (proposition_3_26 hk hi hm)

/-- Every Siegel compactum of a germ with Diophantine rotation angle
contains a neighborhood of its fixed point. This does not assert existence. -/
theorem interior_of_diophantine (hk : SiegelCompactum f K)
    (hd : ANNS.ChapterI.Diophantine θ)
    (hm : deriv f 0 = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)) :
    (0 : ℂ) ∈ interior K := by
  obtain ⟨h, hh, _⟩ := theorem_3_10_ii (hk.branches.regular _ hk.zero)
    hk.branches.fixed rfl hd hm
  exact (normalized_iff_interior hk hd.irrational hm).mp ⟨h, hh⟩

end ANNS.ChapterIII.Dynamics.Perez
