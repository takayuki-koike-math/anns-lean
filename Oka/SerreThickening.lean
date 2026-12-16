module

public import Oka.CartanSerre
public import Oka.PointLift
public import Oka.SteinDual

/-! Finiteness in the presence of nilpotents. The complex algebra structure is the sole extra data, including a concrete split example. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
variable {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}



/-- A thickening in this library carries only a sheaf of rings. To speak of
complex vector spaces, supply the complex scalars and require them to reduce
to the constant functions. No splitting of the reduction is assumed. -/
theorem cartan_serre_thickening (T : Thickening R A) (a : Atlas A)
    (c : ℂ →+* Coeff R ⊤) (hc : (T.map ⊤).comp c = a.scalars)
    {N : SheafOfModules.{0} R} (hN : Coherent R N) (q : ℕ) :
    let _ := complexModule c N q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf R).obj N).H q) := by
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (terminal X) a point
  let u := toPointLift c T a g hc
  have h := grauert u a point_atlas proper_terminal hN q
  have hh := finite_of_direct u.σ point_atlas.scalars point_atlas.scalars_onto q h.1
  have e : (pull u.σ ⊤).comp point_atlas.scalars = c :=
    toPointRing_scalars c (terminal X) point_atlas
  rw [e] at hh
  exact hh

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] in
def dualScalars (a : Atlas A) : ℂ →+* Coeff (Dual.ring A) ⊤ where
  toFun z := (TrivSqZeroExt.inl (a.scalars z) : Dual.Pair A ⊤)
  map_one' := by rw [map_one]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' z w := by rw [map_add]; exact TrivSqZeroExt.ext rfl (add_zero _).symm
  map_mul' z w := by
    rw [map_mul]
    refine TrivSqZeroExt.ext rfl ?_
    change 0 = a.scalars z * 0 + 0 * a.scalars w
    rw [mul_zero,zero_mul,add_zero]

theorem cartan_serre_dual (a : Atlas A)
    {N : SheafOfModules.{0} (Dual.ring A)} (hN : Coherent _ N) (q : ℕ) :
    let _ := complexModule (dualScalars a) N q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf _).obj N).H q) :=
  cartan_serre_thickening (Dual.thickening A) a (dualScalars a) (by ext; rfl) hN q

end Oka.Grauert
