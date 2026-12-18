module

public import Oka.DimensionVanishingParameters

/-! A local Krull dimension bound gives the needed acyclicity around each point of the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {k : ℕ} {C K L E F G : Set X}
variable {U V W : Opens X} {t : X → Fin k → ℂ} {D B : Fin k → Set ℂ}
variable {A : Functions X} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} R}
variable (J : InjectiveResolution M) (T : Thickening R A) (m : Coherent R M)

open AnalyticDimension

include T m in
theorem local_patch (a : Atlas A) (h : AnalyticSubset A E) (l : moduleSupport M ⊆ E)
    {p : X} (hp : p ∈ E) (b : localDim A E p ≤ k) :
    ∃ V : Opens X, p ∈ V ∧ ∀ K : Set X, IsCompact K → K ⊆ V →
      ∀ n : ℕ, k ≤ n+1 → Near J K n := by
  obtain ⟨U,_,u,H⟩ := a p ⊤ trivial
  obtain ⟨t,c,w,s⟩ := local_coordinates a h hp b u H
  obtain ⟨O,uO,g,i⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds u) s)
  obtain ⟨L,d,r,e'⟩ := exists_compact_subset g i
  have e := e'.trans uO
  obtain ⟨V,j,z,v⟩ := a p ⟨interior L,isOpen_interior⟩ r
  have lu : L ⊆ U := fun _ m => (e m).1
  let C := E ∩ L
  have hc : IsCompact C := d.inter_left h.closed
  have vu : V ≤ U := fun _ m => lu (interior_subset (j m))
  have df : DiscreteFibres C t := by
    intro x hx
    filter_upwards [(e hx.2).2 hx.1] with y hy
    exact fun i => hy i.1
  have rC : ∀ x ∈ V, x ∈ moduleSupport M → x ∈ C :=
    fun _ m q => ⟨l q,interior_subset (j m)⟩
  exact ⟨V,z,fun K q y _ => chart J T m v (w _ vu) hc (c.mono (inter_subset_right.trans lu))
    df rC q y⟩
end Oka.Grauert.DimensionVanishing
