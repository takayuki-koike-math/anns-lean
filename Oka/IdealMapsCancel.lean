module

public import Oka.IdealMapsExactSupport

/-! A presentation of a quotient stays a presentation after cancelling an epimorphism on the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

theorem part_onto (v : M ⟶ N) [Epi v] (p : Y) (x : G c N p) (hx : x ∈ part c P N p) :
    ∃ y ∈ part c P M p, morph c p v y = x := by
  let _ := structureAt c M p
  let _ := structureAt c N p
  change x ∈ P p • (⊤ : Submodule (stalk S p) (G c N p)) at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha z _
    obtain ⟨y,rfl⟩ := ComplexStalk.onto c p v z
    exact ⟨a • y,Submodule.smul_mem_smul ha Submodule.mem_top,act_natural c p v a y⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,map_add _ _ _⟩

theorem Presents.cancel {L : SheafOfModules.{0} S} {v : M ⟶ N} [Epi v] {w : N ⟶ L}
    {t : M ⟶ L} (h : Presents c P t) (e : v ≫ w = t) : Presents c P w := by
  have := h.1
  refine ⟨epi_of_epi_fac e,fun p x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨y,rfl⟩ := ComplexStalk.onto c p v x
    exact part_map c v le_rfl y ((h.2 p y).mp (by rw [← e,ComplexStalk.comp]; exact hx))
  · intro hx
    obtain ⟨y,hy,rfl⟩ := part_onto c v p x hx
    rw [← ComplexStalk.comp,e]
    exact (h.2 p y).mpr hy

theorem Local.nested (k : Local Q) (hM : M.IsFiniteType) (i : P ≤ Q) :
    Presents c Q (change D c (𝟙 M) hM k i) :=
  (k.presents D c hM).cancel c (v := proj c P M) (by rw [change_comm,Category.id_comp])
end Oka.Grauert.IdealFamily
