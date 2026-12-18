module

public import Oka.QuotientSpaceMap

/-! The nonreduced analytic inverse image of a closed subspace and its underlying graph in the product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.QuotientSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence IdealFamily Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable (u : Layers.Lift T D g) (F : Ideals S)
variable (a : Atlas A) (b : Atlas B) (h : Local F)

abbrev inverse := zeros (IdealFamily.pulled u F)

abbrev toBase := arrow u F (IdealFamily.pulled u F) le_rfl

abbrev vertical := induced u F (IdealFamily.pulled u F) a b h (h.pulled u) le_rfl

variable (D) in
abbrev base := ClosedQuotient.inclusionLift D F b h

abbrev total := ClosedQuotient.inclusionLift T (IdealFamily.pulled u F) a (h.pulled u)

theorem graph :
    Topology.IsEmbedding (fun z : inverse u F => (z.val,toBase u F z)) := by
  apply Topology.IsEmbedding.of_comp (g := Prod.fst)
    (continuous_subtypeVal.prodMk (toBase u F).hom.continuous) continuous_fst
  exact Topology.IsEmbedding.subtypeVal

include a b in
theorem points (x : X) (p : zeros F) (e : f x = p.val) :
    ∃ z : inverse u F, z.val = x ∧ toBase u F z = p := by
  have k : x ∈ inverse u F := by
    rw [inverse,zeros_pulled u F a b,Set.mem_preimage,e]
    exact p.property
  exact ⟨⟨x,k⟩,rfl,Subtype.ext e⟩

theorem compat (U : Opens Y) (s : Coeff S U) :
    pull (vertical u F a b h).σ (Restriction.cut (zeros F) U)
      (pull (base D F b h).σ U s) =
    pull (total u F a h).σ (pre f U) (pull u.σ U s) :=
  induced_section u F (IdealFamily.pulled u F) a b h (h.pulled u) le_rfl U s

theorem compat_at (x : inverse u F) (s : stalk S (f x.val)) :
    pullAt (vertical u F a b h) x (pullAt (base D F b h) (toBase u F x) s) =
      pullAt (total u F a h) x (pullAt u x.val s) :=
  induced_stalk u F (IdealFamily.pulled u F) a b h (h.pulled u) le_rfl x s
end Oka.Grauert.QuotientSpace
