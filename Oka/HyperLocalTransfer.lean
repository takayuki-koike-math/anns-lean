module

public import Oka.HyperImageSupport
public import Oka.HyperLocalTriangles

/-! A local upper amplitude bound uses the high direct images only on the same open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem near_preimage (p : IsProperMap f) (h : locallyBounded R K)
    {E : Set Y} (e : IsCompact E) :
    ∃ V : Opens Y, E ⊆ V ∧ ∃ u : ℤ, upperOn K u (pre f V) := by
  obtain ⟨D,i,u,b⟩ := local_compact K h (p.isCompact_preimage e)
  let V : Opens Y := ⟨(f '' (D : Set X)ᶜ)ᶜ,(p.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩
  have j : pre f V ≤ D := by
    intro x hx
    exact Classical.byContradiction fun hn => hx ⟨x,hn,rfl⟩
  refine ⟨V,?_,u,fun n l => ZeroOn.mono (b n l) j⟩
  rintro _ y ⟨x,hx,rfl⟩
  exact hx (i y)

theorem local_upper {u : ℤ} {r : ℕ} {V : Opens Y}
    (b : upperOn K u (pre f V))
    (t : ∀ i : ℤ, i ≤ u → ∀ q : ℕ, r < q →
      ZeroOn (((direct σ).rightDerived q).obj (coh K i)) V) :
    upperOn ((direct σ).rightDerivedFunctorPlus.obj K) (u+r) V := by
  intro n e
  apply zeroOn_iff.mpr
  intro y hy d
  obtain ⟨i,q,z,a⟩ := image_witness (σ := σ) K n y d
  rcases le_or_gt i u with k|k
  · exact zeroOn_iff.mp (t i k q (by omega)) hy a
  · exact zeroOn_iff.mp (zero_on_direct σ (b i k) q) hy a
end Oka.Grauert.Hyper
