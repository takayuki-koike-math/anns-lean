module

public import ANNSUedaBridge.GlobalHausdorff

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Eventual vanishing is sufficient in degree zero -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology

variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

open scoped DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable (sp : d.Split)

variable [CompactSpace X]

theorem complete_test {N : ℕ} (tail : ∀ n,N < n → Subsingleton (Global P u p n))
    (x : Along (center V)) : readJet P u p h e d hd sp N x = 0 ↔ x = 0 := by
  refine ⟨fun r => ?_,fun r => by rw [r,map_zero]⟩
  apply (map_eq_zero_iff _ (faithful P u h p e d hd sp)).mp
  apply (components_bijective P u h p e d hd sp).1
  rw [map_zero]
  funext n
  rcases le_or_gt n N with l|l
  · let i : Fin (N+1) := ⟨n, Nat.lt_succ_of_le l⟩
    exact (coordinate_eq P u h p e d hd sp (GlobalSections.series (center V) x) N i).symm.trans
      (congrFun r i)
  · let _ := tail n l
    exact Subsingleton.elim _ _

theorem readJet_bijective (N : ℕ) (tail : ∀ n,N < n → Subsingleton (Global P u p n)) :
    Bijective (readJet P u p h e d hd sp N) :=
  ⟨(injective_iff_map_eq_zero _).mpr fun x => (complete_test P u h p e d hd sp tail x).mp,
    fun x => ⟨_,readJet_assemble P u h p e d hd sp N x⟩⟩

theorem stabilization [FiniteDimensional ℂ (Along (center V))] :
    ∀ᶠ N in atTop,Bijective (readJet P u p h e d hd sp N) := by
  obtain ⟨k,r⟩ := eventually_atTop.mp (finite_tail P u h p e d hd)
  filter_upwards [eventually_ge_atTop k] with N hN
  exact readJet_bijective P u h p e d hd sp N (fun n hn => r n (hN.trans hn.le))

include h e hd sp in
theorem criterion :
    FiniteDimensional ℂ (Along (center V)) ↔
    ∀ᶠ n in atTop,Subsingleton (Global P u p n) := by
  refine ⟨fun _ => finite_tail P u h p e d hd,fun t => ?_⟩
  obtain ⟨N,r⟩ := eventually_atTop.mp t
  let _ := part_finite P u p N
  exact FiniteDimensional.of_injective (readJet P u p h e d hd sp N)
    (readJet_bijective P u h p e d hd sp N (fun n hn => r n hn.le)).1

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
