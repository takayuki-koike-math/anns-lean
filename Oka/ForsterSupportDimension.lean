module

public import Oka.ForsterDimensionTheorem
public import Oka.DenseFrames
public import Oka.SupportDirect
public import Oka.AnalyticSpaceGrauert

/-! The dimension of the support suffices for Forster's bound, including for higher direct images over Stein bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

theorem positive_locus (m : Coherent X.R M) : rankLocus M 1 = moduleSupport M := by
  ext x
  change 1 ≤ number M x ↔ _
  rw [Nat.one_le_iff_ne_zero,ne_eq,number,LocalRank.size_zero X.T X.scalars M x X.atlas (constants X) m.1,
    not_not]

theorem generators_on_support (H : IsStein X.A) (m : Coherent X.R M)
    (b : Bounded X.A (moduleSupport M) d) (r : BoundedBy M n) :
    ∃ s : Fin (n+d) → Sec M ⊤, Thickening.Generates M s :=
  generators_of_locus H m (by rwa [positive_locus m]) r

theorem finite_iff_on_support (H : IsStein X.A) (m : Coherent X.R M)
    (b : Bounded X.A (moduleSupport M) d) :
    (∃ (r : ℕ) (s : Fin r → Sec M ⊤), Thickening.Generates M s) ↔
      ∃ n : ℕ, BoundedBy M n := by
  constructor
  · rintro ⟨r,s,g⟩
    exact ⟨r,lower_bound s g⟩
  rintro ⟨n,h⟩
  exact ⟨n+d,generators_on_support H m b h⟩

variable {Y : AnalyticSpace} (f : X ⟶ Y) (q : ℕ)

theorem image_generators (H : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
    (b : Bounded Y.A (f.base '' moduleSupport M) d)
    (r : BoundedBy ((AnalyticSpace.image f q).obj M) n) :
    ∃ s : Fin (n+d) → Sec ((AnalyticSpace.image f q).obj M) ⊤, Thickening.Generates _ s :=
  generators_on_support H (on_support f h m q) (b.subset (support_direct f.lift.σ h q)) r

theorem image_finite_iff (H : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
    (b : Bounded Y.A (f.base '' moduleSupport M) d) :
    (∃ (r : ℕ) (s : Fin r → Sec ((AnalyticSpace.image f q).obj M) ⊤), Thickening.Generates _ s) ↔
      ∃ n : ℕ, BoundedBy ((AnalyticSpace.image f q).obj M) n :=
  finite_iff_on_support H (on_support f h m q) (b.subset (support_direct f.lift.σ h q))
end Oka.Grauert.Forster
