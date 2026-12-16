module

public import Oka.ProperSupport
public import Oka.CechDirectImage

/-! The support of a higher direct image lies in the closure of the image of the support, with no closure needed for proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)



theorem zero_on_direct (h : ZeroOn M (pre f D)) (q : ℕ) :
    ZeroOn (((direct σ).rightDerived q).obj M) D := by
  let J := injectiveResolution M
  apply ZeroOn.iso (Cech.iso σ J q)
  intro V i s
  choose W k hw t ht using fun x : V => Cech.lift_class σ J q s x x.property
  apply local_eq _ k (fun x hx => ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  intro x
  rw [rst_zero,← ht]
  exact Cech.global_boundary σ _ (h.off J (pre_le f ((k x).trans i)) _)

theorem support_direct_le (M : SheafOfModules.{0} R) (q : ℕ)
    {Z : Set Y} (hc : IsClosed Z) (he : f '' moduleSupport M ⊆ Z) :
    moduleSupport (((direct σ).rightDerived q).obj M) ⊆ Z := by
  let V : Opens Y := ⟨Zᶜ,hc.isOpen_compl⟩
  have h : ZeroOn M (pre f V) :=
    (zeroOn_iff (M := M) (U := pre f V)).mpr fun x hx hs => hx (he ⟨x,hs,rfl⟩)
  intro y hy
  exact Classical.byContradiction fun hn => hy ⟨V,hn,zero_on_direct σ h q⟩

theorem support_direct_closure (M : SheafOfModules.{0} R) (q : ℕ) :
    moduleSupport (((direct σ).rightDerived q).obj M) ⊆ closure (f '' moduleSupport M) :=
  support_direct_le σ M q isClosed_closure subset_closure

theorem support_direct (h : ProperSupport f M) (q : ℕ) :
    moduleSupport (((direct σ).rightDerived q).obj M) ⊆ f '' moduleSupport M :=
  support_direct_le σ M q h.closed_image Subset.rfl

theorem support_direct_compact [T2Space Y] (h : IsCompact (moduleSupport M)) (q : ℕ) :
    IsCompact (moduleSupport (((direct σ).rightDerived q).obj M)) := by
  have hi := h.image f.hom.continuous
  exact hi.of_isClosed_subset (support_closed _) (support_direct_le σ M q hi.isClosed Subset.rfl)

end Oka.Grauert
