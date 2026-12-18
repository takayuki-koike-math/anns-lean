module

public import Oka.AnalyticSetsLocalIdeal

/-! The ordinary closure of the difference of two closed analytic sets is analytic. The local test uses a finite set of defining functions and a presentation of the reduced ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b in
theorem difference (a : AnalyticSubset B E) (t : AnalyticSubset B Z) :
    AnalyticSubset B (closure (E \ Z)) := by
  rw [analytic_iff_equations]
  intro p
  let D := unthick B
  obtain ⟨U,hu,J,fj,s,k⟩ := generating (Nullstellensatz.finite D b a) p
  obtain ⟨V,hv,n,f,hf⟩ := t p
  let W := U ⊓ V
  have i : W ≤ U := inf_le_left
  have j : W ≤ V := inf_le_right
  have hw : p ∈ W := ⟨hu,hv⟩
  let r (l : J) := rst (sheaf D E) i (s l)
  let g (l : Fin n) := ρ B.R j (f l)
  let G (l : Fin n) := missing (fun x => (r x).val) (g l)
  have e (l : Fin n) : EquationsAt B (G l) p :=
    equations D b b.coherent _ _ hw
  apply (EquationsAt.finite_union e).congr
  filter_upwards [W.isOpen.mem_nhds hw] with y hy
  rw [mem_iUnion,mem_closure_iff_frequently]
  have z (l : Fin n) (x : W) :
      B.ev x (D.map W (g l)) = B.ev (⟨x.val,j x.property⟩ : V) (f l) := B.res j x _
  constructor
  · rintro ⟨l,_,h⟩ d
    apply h
    apply (near_ideal D r (k.cut i) hy (g l)).mpr
    filter_upwards [d] with x hx hW hE
    rw [z l (⟨x,hW⟩ : W)]
    exact (hf _).mp (by_contra fun v => hx ⟨hE,v⟩) l
  intro h
  by_contra! e
  have u (l : Fin n) := (near_ideal D r (k.cut i) hy (g l)).mp
    (by_contra fun v => e l ⟨hy,v⟩)
  apply h
  filter_upwards [eventually_all.mpr u,W.isOpen.mem_nhds hy] with x hx hW h'
  apply h'.2
  apply (hf (⟨x,j hW⟩ : V)).mpr
  exact fun l => (z l (⟨x,hW⟩ : W)).symm.trans (hx l hW h'.1)
end Oka.Grauert.AnalyticSets
