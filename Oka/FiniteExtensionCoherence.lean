module

public import Oka.FiniteExtensionRows
public import Oka.FiniteTransfer
public import Oka.ThickScalars

/-! Restriction of scalars along a finite extension reflects coherence. For coherent structure algebra it also preserves it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections Stein.Thickening
variable {X : Type} [TopologicalSpace X]
variable {R S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (φ : R ⟶ S) {M : SheafOfModules.{0} S}
variable {U V W D : Opens X} {p : X} {I J L : Type}

theorem relations [Fintype I] [Fintype J] (g : J → Sec (algebra φ) U)
    (h : Generates (algebra φ) g) (m : Coherent R (forget φ M))
    (s : I → Sec M U) (hp : p ∈ U) :
    Solved S U p I (fun i => Equation M s i) := by
  let t : I × J → Sec (forget φ M) U :=
    fun z => (show Coeff S U from g z.2) • s z.1
  obtain ⟨V,i,hv,L,fl,B,e,w⟩ := solved _ _ m t p hp
  refine ⟨V,i,hv,L,fl,fun l => collect φ g i (B l),
    fun l => (collect_iff φ g s i _).mpr (e l),?_⟩
  intro W j a ha x hx
  obtain ⟨D,k,hd,b,z⟩ := lift_all φ g h (j.trans i) a hx
  have d : Equation (forget φ M) t ((k.trans j).trans i) b := by
    apply (collect_iff φ g s _ _).mp
    rw [show collect φ g ((k.trans j).trans i) b = fun l => ρ S k (a l) from funext z]
    exact Equation.restrict M ha k
  obtain ⟨P,r,hp,c,hc⟩ := w D (k.trans j) b d x hd
  refine ⟨P,r.trans k,hp,fun l => Evaluated.part φ P (c l),?_⟩
  intro l
  have u : mix B (r.trans (k.trans j)) c = cut r b := funext hc
  refine (collect_mix φ g B i (r.trans (k.trans j)) c l).trans ?_
  rw [u]
  exact (lin_cut (M := algebra φ) g ((k.trans j).trans i) (fun q => b (l,q)) r).symm.trans
    ((congrArg (ρ S r) (z l)).trans (rr r k _))

theorem reflect (b : (algebra φ).IsFiniteType) (m : Coherent R (forget φ M)) :
    Coherent S M := by
  refine ⟨finite φ m.1,?_⟩
  intro U n ψ
  apply kernel_of_solved
  intro p hp
  obtain ⟨V,hv,J,fj,g,h⟩ := generating b p
  let i : U ⊓ V ≤ U := inf_le_left
  let s := cols M U ψ
  obtain ⟨W,j,hw,L,fl,B,e,l⟩ := relations φ _ (h.cut (inf_le_right (a := U))) m
    (fun k => rst M i (s k)) (show p ∈ U ⊓ V from ⟨hp,hv⟩)
  refine ⟨W,j.trans i,hw,L,fl,B,fun k => ?_,?_⟩
  · simpa only [Equation,rst_rst] using e k
  intro D r a ha
  apply l D r a
  simpa only [Equation,rst_rst] using ha

theorem coherent_iff [T2Space X] (b : Coherent R (algebra φ)) :
    Coherent R (forget φ M) ↔ Coherent S M :=
  ⟨reflect φ b.1,fun m => push_coherent (f := 𝟙 (TopCat.of X)) φ Layers.finite_id b m⟩
end Oka.Grauert.FiniteExtension
