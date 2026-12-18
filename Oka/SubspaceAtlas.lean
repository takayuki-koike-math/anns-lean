module

public import Oka.SubspacePiece

/-! A subset defined by analytic equations near each of its own points inherits an analytic atlas. The subset need not be closed in the ambient space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

def LocallyAnalytic (B : Functions Y) (E : Set Y) : Prop :=
  ∀ p ∈ E, EquationsAt B E p

theorem local_of_closed (h : AnalyticSubset B E) : LocallyAnalytic B E :=
  fun x _ => analytic_iff_equations.mp h x

theorem local_difference {Z : Set Y} (h : AnalyticSubset B E) (k : IsClosed Z) :
    LocallyAnalytic B (E \ Z) := by
  intro x hx
  apply (analytic_iff_equations.mp h x).congr
  filter_upwards [k.isOpen_compl.mem_nhds hx.2] with y hy
  exact ⟨fun e => ⟨e,hy⟩,fun e => e.1⟩

theorem equations_in_open {I : Type} [Fintype I] (s : I → Coeff B.R V)
    (e : ∀ y : V, y.val ∈ E ↔ ∀ l, B.ev y (s l) = 0) (i : U ≤ V) :
    AnalyticSubset (onOpen B U) {y : U | y.val ∈ E} := by
  apply analytic_iff_equations.mpr
  intro x
  have t : Open.up U ⊤ ≤ V := (Open.up_le U).trans i
  exact ⟨⊤,trivial,I,inferInstance,fun l => ρ B.R t (s l),fun y => by
    change y.val.val ∈ E ↔ ∀ l, B.ev _ (ρ B.R t (s l)) = 0
    simp only [B.res]
    exact e ⟨_,i y.val.property⟩⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem atlas (b : Atlas B) (h : LocallyAnalytic B E) : Atlas (B.induced E) := by
  intro p P hp
  obtain ⟨W,rfl⟩ := ambient P
  obtain ⟨V,hv,I,fI,s,e⟩ := h p.val p.property
  obtain ⟨U,i,hu,k⟩ := b p.val (W ⊓ V) ⟨hp,hv⟩
  exact ⟨cut E U,cut_le E (i.trans inf_le_left),hu,
    stein_piece k (equations_in_open s e (i.trans inf_le_right))⟩
end Oka.Grauert.Restriction
