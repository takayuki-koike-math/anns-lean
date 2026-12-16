module

public import Oka.OpenModuleExtension
public import Oka.ProperLayers

/-! An open direct image with support away from the boundary is coherent. Its support is the same closed set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein Stein.Open
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (U : Opens X) (L : SheafOfModules.{0} (Open.ring U R))


variable {Z : Set X}

theorem pushOpen_bound (hZ : IsClosed Z) (h : moduleSupport L ⊆ Subtype.val ⁻¹' Z) :
    moduleSupport (pushOpen U L) ⊆ Z := by
  intro x hx
  by_contra hne
  apply hx
  refine ⟨⟨Zᶜ,hZ.isOpen_compl⟩,hne,?_⟩
  intro V i s
  have r : pre (inclusion U) V ≤ offSupport L :=
    fun _ hv hs => i hv (h hs)
  exact zero_off L r s

theorem pushOpen_support (hZ : IsClosed Z) (hi : Z ⊆ U)
    (h : moduleSupport L ⊆ Subtype.val ⁻¹' Z) :
    moduleSupport (pushOpen U L) = Subtype.val '' moduleSupport L := by
  have ex (x : U) : x ∈ moduleSupport L ↔ x.val ∈ moduleSupport (pushOpen U L) := by
    rw [← support_iso (extensionIso U L),open_support]
  ext x
  refine ⟨fun hx => ?_,?_⟩
  · let y : U := ⟨x,hi (pushOpen_bound U L hZ h hx)⟩
    exact ⟨y,(ex y).mpr hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact (ex y).mp hy

theorem coherent_by_support {M N : SheafOfModules.{0} R}
    (h : Coherent R M) (hn : moduleSupport N ⊆ U)
    (hl : Coherent (Open.ring U R) (Open.restrict U N)) : Coherent R N := by
  apply coherent_of_cover
  intro x
  by_cases hx : x ∈ U
  · exact ⟨U,hx,hl⟩
  exact ⟨offSupport N,fun t => hx (hn t),
    Layers.zero_from (Open.coherent _ h) (ZeroOn.isZero (zero_off N))⟩

theorem pushOpen_coherent_of {M : SheafOfModules.{0} R}
    (hm : Coherent R M) (hZ : IsClosed Z) (hi : Z ⊆ U)
    (h : moduleSupport L ⊆ Subtype.val ⁻¹' Z) (hl : Coherent (Open.ring U R) L) :
    Coherent R (pushOpen U L) :=
  coherent_by_support U hm ((pushOpen_bound U L hZ h).trans hi)
    (coherent_via_iso (extensionIso U L) hl)

theorem pushOpen_coherent [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {A : Functions X} (T : Thickening R A) (a : Atlas A) (hZ : IsClosed Z) (hi : Z ⊆ U)
    (h : moduleSupport L ⊆ Subtype.val ⁻¹' Z) (hl : Coherent (Open.ring U R) L) :
    Coherent R (pushOpen U L) :=
  pushOpen_coherent_of U L (Layers.restriction T a.coherent) hZ hi h hl

end Oka.Grauert.Locality
