module

public import ANNS.ChapterIII.FiberLaurentExpansion
public import ANNS.ChapterIII.FiberHolomorphicParameter
public import ANNS.ChapterIII.FiberCoefficientUnique

/-! # ANNS III.2.205–207. Holomorphic fibre expansions on products in a complex atlas -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

abbrev window (B : Atlas X) (W : Opens X) (x : X) :=
  Atlas.coordsOn (B.chart x) (W : Set X)

theorem window_open (B : Atlas X) (W : Opens X) (x : X) : IsOpen (window B W x) :=
  Atlas.open_coords _ W.isOpen

theorem window_mem (B : Atlas X) (hx : x ∈ W) : (B.chart x).e x ∈ window B W x :=
  Atlas.mem_coords (B.mem x) hx

def ProductHol (B : Atlas X) (W : Opens X) (A : Opens ℂ) (F : X → ℂ → ℂ) : Prop :=
  ∀ x : X, AnalyticOnNhd ℂ (uncurry (F ∘ (B.chart x).e.symm))
    (window B W x ×ˢ (A : Set ℂ))

theorem ProductHol.mono (h : ProductHol B W A F) (i : Z ≤ W) (j : D ≤ A) :
    ProductHol B Z D F :=
  fun x => (h x).mono (fun _ k => ⟨⟨k.1.1,i k.1.2⟩,j k.2⟩)

theorem ProductHol.fiber (h : ProductHol B W A F) (hx : x ∈ W) :
    AnalyticOnNhd ℂ (F x) A := by
  intro z hz
  let y := (B.chart x).e x
  have h' := h x (y,z) ⟨window_mem B hx,hz⟩
  have p : AnalyticAt ℂ (fun w : ℂ => (y,w)) z := analyticAt_const.prod analyticAt_id
  have l := h'.comp (f := fun w => (y,w)) p
  change AnalyticAt ℂ (F ((B.chart x).e.symm ((B.chart x).e x))) z at l
  rwa [(B.chart x).e.left_inv (B.mem x)] at l

theorem ProductHol.coefficient (h : ProductHol B W A F) (p : Radial A)
    (n : ℤ) (hx : x ∈ W) : B.Good (fun y => expand A (F y) n) x :=
  parameter_prod (window_open B W x) p.base.1
    ((h x).mono (Set.prod_mono Subset.rfl (p.circle p.base))) n _ (window_mem B hx)

theorem ProductHol.of_fiber {g : ℂ → ℂ} (B : Atlas X) (W : Opens X)
    (hg : AnalyticOnNhd ℂ g A) : ProductHol B W A (fun _ => g) := by
  intro x z hz
  exact (hg _ hz.2).comp (analyticAt_snd (𝕜 := ℂ))

end ANNS.ChapterIII.FiberExpansion


