module

public import Oka.AdicGenerators
public import Oka.StalkPowerBound

/-! The sum of the images of multiplication on a complex stalk, and its functorial properties. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Parameter ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l m : List (Coeff S ⊤)}


def multiples (L : SheafOfModules.{0} S) : List (Coeff S ⊤) → Submodule ℂ (G c L p)
  | [] => ⊥
  | z::l => (scale D c L p z).range ⊔ multiples L l

theorem mem_cons {z : Coeff S ⊤} {x : G c L p} :
    x ∈ multiples D c p L (z::l) ↔
      ∃ a b : G c L p, b ∈ multiples D c p L l ∧ scale D c L p z a + b = x := by
  rw [multiples,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,b,hb,rfl⟩
    exact ⟨a,b,hb,rfl⟩
  · rintro ⟨a,b,hb,rfl⟩
    exact ⟨_,⟨a,rfl⟩,b,hb,rfl⟩

theorem scale_mem {z : Coeff S ⊤} (hz : z ∈ l) (x : G c L p) :
    scale D c L p z x ∈ multiples D c p L l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hz)
  | cons s l ih =>
    rw [multiples]
    rcases List.mem_cons.mp hz with rfl | h
    · exact Submodule.mem_sup_left ⟨_,rfl⟩
    · exact Submodule.mem_sup_right (ih h)

theorem multiples_le (L : SheafOfModules.{0} S) (h : Refines l m) :
    multiples D c p L l ≤ multiples D c p L m := by
  induction l with
  | nil => exact bot_le
  | cons z l ih =>
    rw [multiples]
    refine sup_le ?_ (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
    obtain ⟨w,hw,t,rfl⟩ := h z List.mem_cons_self
    rintro _ ⟨x,rfl⟩
    rw [scale_mul]
    exact scale_mem D c p hw _

theorem morph_scale (a : L ⟶ N) (z : Coeff S ⊤) (x : G c L p) :
    morph c p a (scale D c L p z x) = scale D c N p z (morph c p a x) := by
  rw [scale,scale,← ComplexStalk.comp,← ComplexStalk.comp,Parameter.natural]

theorem morph_mem (a : L ⟶ N) {x : G c L p} (h : x ∈ multiples D c p L l) :
    morph c p a x ∈ multiples D c p N l := by
  induction l generalizing x with
  | nil =>
    rw [multiples,Submodule.mem_bot] at h ⊢
    rw [h,map_zero]
  | cons z l ih =>
    obtain ⟨v,w,hw,rfl⟩ := (mem_cons _ _ _).mp h
    exact (mem_cons _ _ _).mpr ⟨morph c p a v,_,ih hw,by rw [map_add,morph_scale]⟩

theorem lift_multiples (a : L ⟶ N) (b : K ⟶ N)
    (le : (morph c p a).range ≤ (morph c p b).range)
    {x : G c L p} (h : x ∈ multiples D c p L l) :
    ∃ y ∈ multiples D c p K l, morph c p b y = morph c p a x := by
  induction l generalizing x with
  | nil =>
    rw [multiples,Submodule.mem_bot] at h
    exact ⟨0,Submodule.zero_mem _,by rw [h,map_zero,map_zero]⟩
  | cons z l ih =>
    obtain ⟨v,w,hw,rfl⟩ := (mem_cons _ _ _).mp h
    obtain ⟨r,hr⟩ := le ⟨v,rfl⟩
    obtain ⟨s,hs,he⟩ := ih hw
    exact ⟨_,(mem_cons _ _ _).mpr ⟨r,s,hs,rfl⟩,
      by rw [map_add,map_add,morph_scale,morph_scale,hr,he]⟩

end Oka.Grauert.Adic
