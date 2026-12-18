module

public import Oka.IdealSteinRadical

/-! Sums of locally generated ideal families and their zero sets on a possibly nonreduced space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) {E : Set Y} {p : Y} {U V : Opens Y}
variable {I J : Type} {P Q : Ideals S}

theorem Defines.sup {s : I → Coeff S U} {t : J → Coeff S U}
    (a : Defines P s) (b : Defines Q t) : Defines (P ⊔ Q) (Sum.elim s t) := by
  intro y h
  rw [Pi.sup_apply,a y h,b y h]
  have e : Set.range (fun i => germ S h (Sum.elim s t i)) =
      Set.range (fun i => germ S h (s i)) ∪ Set.range (fun j => germ S h (t j)) := by
    ext z
    constructor
    · rintro ⟨i|j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      exact Or.inr ⟨j,rfl⟩
    rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    exact ⟨Sum.inr j,rfl⟩
  rw [generated,generated,generated,e,Ideal.span_union]

theorem Local.sup (h : Local P) (g : Local Q) : Local (P ⊔ Q) := by
  intro p
  obtain ⟨U,u,I,a,r,m⟩ := h p
  obtain ⟨V,v,J,b,s,n⟩ := g p
  exact ⟨U ⊓ V,⟨u,v⟩,I ⊕ J,inferInstance,_,
    (m.restrict inf_le_left).sup (n.restrict inf_le_right)⟩

include D in
theorem zeros_sup (b : Atlas B) (P Q : Ideals S) : zeros (P ⊔ Q) = zeros P ∩ zeros Q := by
  ext p
  rw [mem_inter_iff,zeros_iff D b,zeros_iff D b,zeros_iff D b,Pi.sup_apply,sup_le_iff]

theorem global_single (s : Coeff S ⊤) : Local (fun p => Ideal.span {global S p s}) := by
  intro p
  refine ⟨⊤,trivial,Unit,inferInstance,fun _ => s,fun y hy => ?_⟩
  rw [generated,Set.range_const]

theorem zeros_single (b : Atlas B) (s : Coeff S ⊤) :
    zeros (fun p => Ideal.span {global S p s}) = {p | Parameter.value D s p = 0} := by
  ext p
  rw [zeros_iff D b,Ideal.span_singleton_le_iff_mem,mem_maximal,eval_global,Set.mem_ofPred_eq]
end Oka.Grauert.IdealFamily
