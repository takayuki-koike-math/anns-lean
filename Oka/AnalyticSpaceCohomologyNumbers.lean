module

public import Oka.AnalyticSpaceCohomologyPoint
public import Oka.AnalyticSpaceTerminal
public import Oka.AlternatingNumbers

/-! For a coherent sheaf with compact support, absolute cohomology consists of finite dimensional spaces vanishing in high degrees. The Euler characteristic is a finite alternating sum. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Cohomology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable (h : IsCompact (moduleSupport M)) (m : Coherent X.R M)

def number (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) (q : ℕ) : ℕ :=
  Module.finrank ℂ ↥(H X M q)

def chi (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) : ℤ :=
  Curve.alternating (number X M)

include h m

theorem finite_support (q : ℕ) : FiniteDimensional ℂ ↥(H X M q) :=
  finite (toPoint X) M q (properSupport_of_compact _ h) m

theorem number_zero (q : ℕ) : number X M q = 0 ↔ Subsingleton ↥(H X M q) :=
  let _ := finite_support h m q
  Module.finrank_zero_iff

theorem high_vanishing : ∃ a, ∀ q ≥ a, Subsingleton ↥(H X M q) := by
  obtain ⟨U,a,u,d⟩ := local_vanishing (toPoint X) (properSupport_of_compact _ h) star
  refine ⟨a,fun q k => ?_⟩
  let E := (image (toPoint X) q).obj M
  have z : ZeroOn E U := d (Set.Subset.refl _) m q k
  have b (s : G pt.scalars E star) : s = 0 := by
    obtain ⟨V,i,v,x,rfl⟩ := ComplexStalk.repr s u
    rw [z i x,ComplexStalk.at_zero]
  let e := point (toPoint X) M q star
  constructor
  intro x y
  apply e.symm.injective
  exact (b _).trans (b _).symm

theorem number_bound : ∃ a, ∀ q ≥ a, number X M q = 0 := by
  obtain ⟨a,k⟩ := high_vanishing h m
  exact ⟨a,fun q j => (number_zero h m q).mpr (k q j)⟩

theorem chi_range : ∃ a, ∀ b ≥ a, chi X M =
    ∑ q ∈ Finset.range b, (-1 : ℤ)^q * (number X M q : ℤ) := by
  obtain ⟨a,k⟩ := number_bound h m
  exact ⟨a,fun b i => Curve.alternating_eq fun q j => k q (i.trans j)⟩
end Cohomology
end Oka.Grauert.AnalyticSpace
