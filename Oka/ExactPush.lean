module

public import Oka.LocalImage
public import Oka.FiniteTransfer

/-! Exactness for direct images under a closed map with separated finite fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M N : SheafOfModules.{0} R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

abbrev direct : SheafOfModules.{0} R ⥤ SheafOfModules.{0} S :=
  SheafOfModules.pushforward (F := Opens.map f) σ

scoped instance direct_additive : (direct σ).Additive where
  map_add := by intros; ext; rfl

variable [T2Space X]

theorem push_lifts (h : FiniteOver f) (a : M ⟶ N) (s : Sec (push σ N) U)
    (hs : lifts a (upstairs σ N U s)) :
    lifts ((direct σ).map a) s := by
  intro y hy
  choose A i hx t ht using fun x : Fiber f y => hs x
    (show x.val ∈ pre f U by change f x.val ∈ U; rw [x.property]; exact hy)
  obtain ⟨V,j,hyV,B,hB,hV,hc,hd⟩ := h.shrink hy A hx
  obtain ⟨z,hz⟩ := glue M hV hc hd (fun x => rst M (hB x) (t x))
  refine ⟨V,j,hyV,(upstairs σ M V).symm z,?_⟩
  change action a (pre f V) z = rst N (pre_le f j) (upstairs σ N U s)
  apply local_eq N hV hc
  intro x
  rw [← action_res,hz,action_res,ht,rst_rst,rst_rst]

theorem push_exact (h : FiniteOver f) (C : ShortComplex (SheafOfModules.{0} R)) (hc : C.Exact) :
    (C.map (direct σ)).Exact := by
  rw [exact_iff] at hc ⊢
  intro U t ht
  exact push_lifts σ h C.f t (hc (pre f U) (upstairs σ C.X₂ U t) ht)

theorem preserves_homology (h : FiniteOver f) : (direct σ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (push_exact σ h)

end Oka.Transfer
