module

public import Oka.JetKrull
public import Oka.AnalyticNonflatLocus

/-! Lengths of the local ring and of a coherent stalk modulo powers of the maximal ideal. -/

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


abbrev scalarTower :
    let _ := StalkRing.ring D p
    let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
    IsScalarTower ℂ (stalk S p) (stalk S p) := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  exact ⟨fun z x y => mul_assoc (StalkModule.constants c p z) x y⟩

abbrev ringJet (n : ℕ) : ModuleCat.{0} ℂ :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := scalarTower D c p
  ModuleCat.of ℂ (JetLength.scalars (maximal D p ^ n))

def ringLength (n : ℕ) := Module.finrank ℂ (ringJet D c p n)

abbrev jet (n : ℕ) := G c M p ⧸ powers D c M p n

def lengthAt (n : ℕ) := Module.finrank ℂ (jet D c M p n)

theorem first : lengthAt D c M p 1 = size D c M p := rfl

include hc

theorem ring_finite (n : ℕ) : FiniteDimensional ℂ (ringJet D c p n) := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := scalarTower D c p
  have := StalkRing.noetherian D b p
  refine JetLength.finite_powers (maximal D p) (StalkRing.eval D p) ?_ n
  intro x
  change StalkModule.constants c p (StalkRing.eval D p x) * 1 - x ∈ maximal D p
  rw [mul_one,mem_maximal,map_sub,evaluate D c p b hc,sub_self]

theorem jet_finite (hM : M.IsFiniteType) (n : ℕ) :
    FiniteDimensional ℂ (jet D c M p n) := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := scalarTower D c p
  let _ := structureAt c M p
  let _ := tower c M p
  obtain ⟨U,hp,I,fI,v,hv⟩ := generating hM p
  exact JetLength.finite (maximal D p ^ n) _
    ((onto_iff c M p _).mpr (germs_generate c hv hp)) (ring_finite D c p b hc n)

theorem length_bound (hM : M.IsFiniteType) (n : ℕ) :
    lengthAt D c M p n ≤ size D c M p * ringLength D c p n := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := scalarTower D c p
  let _ := structureAt c M p
  let _ := tower c M p
  obtain ⟨U,hp,v,hv⟩ := minimal D c M p b hc hM
  have h := JetLength.bound (maximal D p ^ n) (germs c v hp)
    ((onto_iff c M p _).mpr (germs_generate c hv hp)) (ring_finite D c p b hc n)
  rw [Fintype.card_fin] at h
  exact h

end Oka.Grauert.LocalRank
