module

public import Oka.NullLocal

/-! Set-theoretically isolated equations define an ideal containing a power of each element of the maximal ideal. The equations may also have empty zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)

theorem list_eq (p : Y) (l : List (Coeff S ⊤)) :
    germIdeal p l = generated (fun j => l.get j) (show p ∈ (⊤ : Opens Y) from trivial) := by
  refine le_antisymm ((germIdeal_le _ _ _).mpr ?_) (Ideal.span_le.mpr ?_)
  · intro z hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact Ideal.subset_span (mem_range_self j)
  · rintro _ ⟨j,rfl⟩
    exact (germIdeal_le p l _).mp le_rfl _ (List.get_mem _ _)

include b
theorem only (p : Y) (l : List (Coeff S ⊤)) (h : Adic.Only D l p) :
    Locality.AtPoint D p (germIdeal p l) := by
  let _ := StalkRing.ring D p
  intro x hx
  obtain ⟨V,i,hv,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  have he : VanishesOn D (fun j => ρ S i (l.get j)) s := by
    intro y hy
    simp only [D.map_res,B.res] at hy
    have eq : y.val = p := by
      apply h
      intro z hz
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
      exact hy j
    rw [mem_maximal,eval_germ] at hx
    rwa [show y = (⟨p,hv⟩ : V) from Subtype.ext eq]
  have e := member D b hv _ s he
  rw [restricted,← list_eq] at e
  exact Ideal.mem_radical_iff.mp e

variable [T2Space Y] {I : Ideal (stalk S p)}
theorem closed (P : LocalAdic.Equations S p I) (h : P.closedAt D) : Locality.AtPoint D p I := by
  have k := only (Locality.openThick D P.U) (Locality.sub_atlas b P.U) P.x P.list h
  intro x hx
  have hv : x ∈ Ideal.map (fromOpen S P.U P.x) (maximal (Locality.openThick D P.U) P.x) := by
    rw [maximal_open]
    exact hx
  obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (fromOpen S P.U P.x).surjective).mp hv
  obtain ⟨n,hn⟩ := k y hy
  refine ⟨n,?_⟩
  rw [← map_pow]
  exact P.eq.le (Ideal.mem_map_of_mem _ hn)

theorem atPoint_iff (I : Ideal (stalk S p)) :
    Locality.AtPoint D p I ↔ ∃ P : LocalAdic.Equations S p I, P.closedAt D :=
  ⟨fun h => ⟨_,LocalAdic.primary_closed D b p I h⟩,fun ⟨P,h⟩ => closed D b P h⟩
end Oka.Grauert.Nullstellensatz
