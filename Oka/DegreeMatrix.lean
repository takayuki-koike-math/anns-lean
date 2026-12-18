module

public import Oka.MatrixCutLocal
public import Oka.EulerManifold

/-! A common local matrix for a relation-lifting locus and an integer-valued function. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {g : Y → Prop} {w : Y → ℤ}

def MatrixTest (D : Thickening S B) (g : Y → Prop) (w : Y → ℤ) (p : Y) : Prop :=
  ∃ (U : Opens Y), p ∈ U ∧
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (v : I → Row S J U) (z : ℤ),
    ∀ y ∈ U, (g y ↔ LiftsAt D v y) ∧ w y + (rowRank D v y : ℤ) = z

variable {D} (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S))
include hc hr

theorem MatrixTest.equations (r : MatrixTest D g w p) : EquationsAt B {y | ¬ g y} p := by
  obtain ⟨U,hp,I,J,fI,fJ,v,z,h⟩ := r
  apply (kernel_failure D c b hc hr v hp).congr
  filter_upwards [U.isOpen.mem_nhds hp] with y hy
  exact not_congr (h y hy).1.symm

theorem MatrixTest.near (r : MatrixTest D g w p) (a : g p) :
    ∀ᶠ y in 𝓝 p, g y ∧ w y = w p := by
  obtain ⟨U,hp,I,J,fI,fJ,v,z,h⟩ := r
  have t := ranks_near D c b hc hr v hp ((h p hp).1.mp a)
  filter_upwards [U.isOpen.mem_nhds hp,t] with y hy e
  have := (h p hp).2
  have l := (h y hy).2
  rw [e.1] at l
  exact ⟨(h y hy).1.mpr e.2,by omega⟩
end Oka.Grauert.Perfect
