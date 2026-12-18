module

public import Oka.UniformStationary
public import Oka.NullGenerators
public import Oka.AnalyticIntersections

/-! Around a compact set an arbitrary intersection of closed analytic sets reduces to a finite subintersection. No common defining neighbourhood for the equations is assumed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}

theorem vanishing_le (i : Z ⊆ L) : vanishing D L ≤ vanishing D Z := by
  intro U s h y hy
  exact h y (i hy)

theorem one_vanish (h : IsClosed Z) (hp : p ∉ Z) (v : p ∈ V) :
    ∃ U : Opens Y, U ≤ V ∧ p ∈ U ∧ (1 : Coeff S U) ∈ (vanishing D Z).obj (op U) := by
  let U := V ⊓ (⟨Zᶜ,h.isOpen_compl⟩ : Opens Y)
  exact ⟨U,inf_le_left,⟨v,hp⟩,fun y hy => False.elim (y.property.2 hy)⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (G : T → Set Y) (h : ∀ t, AnalyticSubset B (G t))
include b h

theorem compact (k : IsCompact E) :
    ∃ (F : Finset T) (V : Opens Y), E ⊆ V ∧
      ∀ p ∈ V, p ∈ (⋂ t, G t) ↔ p ∈ ⋂ j : F, G j.val := by
  let R := unthick B
  let K := fun t => vanishing R (G t)
  have u (t : T) := Nullstellensatz.coherent R b b.coherent (h t)
  obtain ⟨F,V,i,e⟩ := Uniformity.finite_sum R b.scalars b b.coherent K u k
  refine ⟨F,V,i,fun p hp => ⟨fun m => mem_iInter.mpr
    (fun j => mem_iInter.mp m j.val),fun m => mem_iInter.mpr ?_⟩⟩
  intro t
  by_contra z
  obtain ⟨U,j,hu,a⟩ := one_vanish R (h t).closed z hp
  have q : (1 : Coeff B.R U) ∈ (⨆ t, K t).obj (op U) := (le_iSup K t) _ a
  rw [e U j] at q
  have le : (⨆ j : F, K j.val) ≤ vanishing R {p} :=
    iSup_le (fun s => vanishing_le R (singleton_subset_iff.mpr (mem_iInter.mp m s)))
  have eq : B.ev (⟨p,hu⟩ : U) (R.map U 1) = 0 := le _ q ⟨p,hu⟩ rfl
  rw [map_one,map_one] at eq
  exact one_ne_zero eq

theorem arbitrary : AnalyticSubset B (⋂ t, G t) := by
  apply analytic_iff_equations.mpr
  intro p
  obtain ⟨F,V,hv,e⟩ := compact b G h (isCompact_singleton (x := p))
  apply (EquationsAt.finite_inter (G := fun j : F => G j.val)
    (fun j => analytic_iff_equations.mp (h j.val) p)).congr
  filter_upwards [V.isOpen.mem_nhds (hv (mem_singleton p))] with y hy
  exact (e y hy).symm
end Oka.Grauert.AnalyticSets
