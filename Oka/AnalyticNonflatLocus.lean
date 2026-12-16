module

public import Oka.StalkSubbasis
public import Oka.AnalyticIntersections
public import Oka.ConstantRank
public import Oka.AtlasCoherence

/-! Equations for the nonflat locus, even when the coherent structure sheaf has nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


include hc

theorem nonflat (hS : Coherent S (SheafOfModules.unit S)) (hM : Coherent S M) :
    AnalyticSubset B {y | ¬ FlatAt D c M y} := by
  apply analytic_iff_equations.mpr
  intro p
  obtain ⟨U,hp,I,fI,s,hs⟩ := generating hM.1 p
  let L := Fin (Fintype.card I + 1)
  let bad := fun (r : L) (u : Fin r.val → I) => fails c (s ∘ u)
  have he : EquationsAt B (⋂ r, ⋂ u, bad r u) p :=
    EquationsAt.finite_inter fun r => EquationsAt.finite_inter fun u =>
      fails_equations D c b hS hM (s ∘ u) hs hp
  apply he.congr
  filter_upwards [U.isOpen.mem_nhds hp] with y hy
  simp only [bad,mem_iInter,fails,Set.mem_ofPred_eq,
    subbasis D c M y b hc _ hM (germs_generate c hs hy),not_exists]
  exact ⟨fun h r u => (h r u).choose_spec,fun h r u => ⟨hy,h r u⟩⟩

theorem nonfree (hS : Coherent S (SheafOfModules.unit S)) (hM : Coherent S M) :
    AnalyticSubset B {y | ¬ ∃ r, FreeNear M y r} := by
  simpa only [flat_iff D c M _ b hM] using nonflat D c M b hc hS hM

omit hc in
include b in
theorem reduced_nonfree [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (N : SheafOfModules.{0} B.R) (hN : Coherent B.R N) :
    AnalyticSubset B {y | ¬ ∃ r, FreeNear N y r} :=
  nonfree B.trivialThickening b.scalars N b rfl (Atlas.coherent b) hN

end Oka.Grauert.LocalRank
