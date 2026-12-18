module

public import Oka.NormalizeRetract
public import Oka.Denominator

/-! An intrinsic regular locus and its density on an arbitrary reduced analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

/-- The regular locus, using local holomorphic retractions in arbitrary models. -/
def reg (A : Functions X) : Set X :=
  {x | ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (Z : Set V) (u : X → V) (v : V → X),
      Model A Z u v x ∧ u x ∈ Third.smooth Z}

theorem Model.reg_iff [FiniteDimensional ℂ V] (m : Model A Z u v p) :
    p ∈ reg A ↔ u p ∈ Third.smooth Z := by
  constructor
  · rintro ⟨W,_,_,_,T,w,r,n,t⟩
    exact n.smooth_change m t
  exact fun h => ⟨V,inferInstance,inferInstance,inferInstance,Z,u,v,m,h⟩

theorem open_reg (A : Functions X) : IsOpen (reg A) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨V,_,_,_,Z,u,v,m,h⟩
  filter_upwards [m.near,m.atPoint.cont.eventually (Third.smooth_near h)] with y my hy
  exact my.reg_iff.mpr (hy my.atPoint.mem)

theorem Model.dense_reg [FiniteDimensional ℂ V] (m : Model A Z u v p) :
    p ∈ closure (reg A) := by
  rw [mem_closure_iff_frequently]
  intro h
  have d := (Third.smooth_dense m.atPoint.analytic).self_of_nhds m.atPoint.mem
  apply d
  suffices t : ∀ᶠ z in 𝓝[Z] (u p), z ∉ Third.smooth Z from
    (eventually_nhdsWithin_iff.mp t).mono fun _ a b => a b.1 b
  filter_upwards [m.atPoint.back.eventually h,m.atPoint.back.eventually m.near,
    m.atPoint.right] with z hz t e h'
  exact hz (t.reg_iff.mpr (e.symm ▸ h'))

theorem dense_reg (a : Atlas A) : Dense (reg A) := by
  intro p
  obtain ⟨_,_,_,_,m⟩ := exists_model a p
  exact m.dense_reg
end Oka.Grauert.Normalize
