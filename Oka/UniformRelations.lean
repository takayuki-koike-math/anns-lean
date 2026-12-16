module

public import Oka.UniformPlace
public import Oka.CutCoherent
public import Oka.StalkModuleStructure

/-! If a relation between a fixed finite family holds as a germ at p, it holds on a whole neighbourhood chosen independently of the holomorphic row of coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {M N : SheafOfModules.{0} A.R}

variable (c : ℂ →+* Coeff A.R ⊤) (s : I → Sec M U)

theorem holds_germ (i : W ≤ U) (p : W) (b : Row A.R I W) :
    holds i s p b ↔ ComplexStalk.germ c M p.property (lin s i b) = 0 := by
  constructor
  · rintro ⟨L,l,hp,e⟩
    rw [← ComplexStalk.at_res c l hp,lin_cut,e,ComplexStalk.at_zero]
  intro h
  obtain ⟨L,hp,l,e⟩ := ComplexStalk.vanishes h
  exact ⟨L,l,hp,(lin_cut _ _ _ _).symm.trans e⟩

theorem zero_of_germs {v : Sec M V} (h : ∀ y : V, ComplexStalk.germ c M y.property v = 0) :
    v = 0 := by
  choose W hw i e using fun y => ComplexStalk.vanishes (h y)
  exact local_eq M i (fun y hy => ⟨⟨y,hy⟩,hw _⟩) v 0 (fun y => (e y).trans (rst_zero _ _).symm)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
include a

theorem rows (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧ ∀ b : Row A.R I U,
      ComplexStalk.germ c M hp (lin s le_rfl b) = 0 → lin s i (cut i b) = 0 := by
  obtain ⟨W,i,hw,⟨D⟩⟩ := place_near a p hp
  obtain ⟨V,l,hv,k⟩ := small_open (⟨p,hw⟩ : W) (chart D i s _)
  refine ⟨V,l.trans i,hv,fun b hb => ?_⟩
  have h : holds i s (⟨p,hw⟩ : W) (cut i b) := by
    rw [holds_germ c,← lin_cut s le_rfl b i,ComplexStalk.at_res]
    exact hb
  apply zero_of_germs c
  intro y
  have he := (holds_germ c s i _ _).mp (k y _ h)
  rw [← cut_cut l i b,← lin_cut,ComplexStalk.at_res]
  exact he
end Oka.Grauert.Uniformity
