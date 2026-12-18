module

public import Oka.IdealFamilyPull

/-! At any chosen base point, a finite sublist of a global ideal induces exactly its extension to the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

theorem germ_list [Fintype I] (v : I → Coeff S ⊤) (p : Y) :
    germIdeal p (Finset.univ.toList.map v) = Nullstellensatz.idealAt v p := by
  apply eq_of_forall_ge_iff
  intro K
  rw [germIdeal_le,Nullstellensatz.idealAt,Nullstellensatz.generated,Ideal.span_le,
    range_subset_iff]
  simp only [List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,forall_true_left]
  rfl

include D in
theorem finite_at (b : Atlas B) (K : Ideal (Coeff S ⊤)) (p : Y) :
    ∃ l : List (Coeff S ⊤), (∀ t ∈ l, t ∈ K) ∧
      germIdeal p l = AnalyticSets.ext K p := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.noetherian D b p
  obtain ⟨F,e⟩ := Uniformity.finite_span (R := stalk S p)
    (fun i : K => StalkRing.global S p i.val)
  refine ⟨Finset.univ.toList.map (fun i : F => i.val.val),?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact i.val.property
  · rw [germ_list,AnalyticSets.ext_eq]
    exact e.symm

theorem finite_le {K : Ideal (Coeff S ⊤)} {l : List (Coeff S ⊤)} (h : ∀ t ∈ l, t ∈ K)
    (p : Y) : germIdeal p l ≤ AnalyticSets.ext K p :=
  (germIdeal_le _ _ _).mpr fun t ht => Ideal.mem_map_of_mem _ (h t ht)

theorem part_mono (M : SheafOfModules.{0} S) (p : Y) (h : P p ≤ Q p) :
    part c P M p ≤ part c Q M p := by
  let _ := structureAt c M p
  exact Submodule.smul_mono h le_rfl

theorem part_eq (M : SheafOfModules.{0} S) (p : Y) (h : P p = Q p) :
    part c P M p = part c Q M p :=
  le_antisymm (part_mono c M p h.le) (part_mono c M p h.ge)
end Oka.Grauert.IdealFamily
