module

public import Oka.CoefficientCuts

/-! The quotient by a finitely generated ideal, its universal property and support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cuts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R}
variable {F : SheafOfModules.{0} B.R}


def modList (F : SheafOfModules.{0} B.R) : List B.Global → SheafOfModules.{0} B.R
  | [] => F
  | z::l => quotient (modList F l) z

def toMod (F : SheafOfModules.{0} B.R) :
    (l : List B.Global) → F ⟶ modList F l
  | [] => 𝟙 _
  | z::l => toMod F l ≫ cokernel.π (multiply (modList F l) z)

instance epi_toMod (l : List B.Global) : Epi (toMod F l) := by
  induction l with
  | nil => exact inferInstanceAs (Epi (𝟙 F))
  | cons z l ih => exact inferInstanceAs (Epi (toMod F l ≫ cokernel.π (multiply (modList F l) z)))

theorem natural (z : B.Global) (u : F ⟶ N) : multiply F z ≫ u = u ≫ multiply N z := by
  ext U x
  exact map_smul (action u U.unop) (ρ B.R le_top z) x

theorem kills (l : List B.Global) {z : B.Global} (hz : z ∈ l) :
    multiply F z ≫ toMod F l = 0 := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hz)
  | cons a l ih =>
    change multiply F z ≫ toMod F l ≫ cokernel.π (multiply (modList F l) a) = 0
    rw [← Category.assoc]
    rcases List.mem_cons.mp hz with rfl | h
    · rw [natural,Category.assoc,cokernel.condition,comp_zero]
    · rw [ih h,zero_comp]

theorem factor (l : List B.Global) (u : F ⟶ N) (h : ∀ z ∈ l, multiply F z ≫ u = 0) :
    ∃! v : modList F l ⟶ N, toMod F l ≫ v = u := by
  induction l with
  | nil =>
    exact ⟨u,Category.id_comp _,fun v e => (Category.id_comp v).symm.trans e⟩
  | cons z l ih =>
    obtain ⟨v,hv,_⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have e : multiply (modList F l) z ≫ v = 0 := by
      rw [← cancel_epi (toMod F l),← Category.assoc,← natural,Category.assoc,hv,comp_zero]
      exact h _ List.mem_cons_self
    let w := cokernel.desc _ v e
    have he : toMod F (z::l) ≫ w = u := by
      change (toMod F l ≫ cokernel.π (multiply (modList F l) z)) ≫ cokernel.desc _ v e = u
      rw [Category.assoc,cokernel.π_desc,hv]
    exact ⟨w,he,fun v' h' => (cancel_epi _).mp (h'.trans he.symm)⟩

theorem coherent (h : Coherent B.R F) (l : List B.Global) : Coherent B.R (modList F l) := by
  induction l with
  | nil => exact h
  | cons z l ih => exact cokernel_coherent (multiply (modList F l) z) ih.1 ih

theorem zero (l : List B.Global) (h : ∃ z ∈ l, ∃ d, d * ρ B.R (le_top (a := U)) z = 1) :
    ZeroOn (modList F l) U := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h.choose_spec.1)
  | cons z l ih =>
    apply quotient_off (F := modList F l) z
    obtain ⟨a,ha,he⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr he
    · exact Or.inl (ih ⟨a,ha,he⟩)

theorem support (b : Atlas B) (l : List B.Global)
    (h : ∀ y ∈ U, ∃ z ∈ l, B.val z y ≠ 0) : ZeroOn (modList F l) U := by
  intro W i t
  choose z hz he using fun x : W => h x (i x.property)
  choose D hd d ed using fun x : W => b.inverse x (z x) (he x)
  apply local_eq _ (A := fun x => W ⊓ D x) (fun _ => inf_le_left)
    (fun x hx => ⟨⟨x,hx⟩,hx,hd ⟨x,hx⟩⟩)
  intro x
  rw [rst_zero]
  exact zero l (U := D x) ⟨z x,hz x,d x,ed x⟩ inf_le_right _

end Oka.Grauert.Cuts
