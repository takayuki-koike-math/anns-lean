module

public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! A concrete description of a ring stalk by representatives on open neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Classical
namespace Oka.StalkModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {Y : Type} [TopologicalSpace Y] {A : Type} [Ring A]
variable (F : TopCat.Presheaf RingCat.{0} (TopCat.of Y)) (p : Y)

theorem common_section (x y : F.stalk p) :
    ∃ (U : Opens Y) (hp : p ∈ U) (s t : F.obj (op U)),
      F.germ U p hp s = x ∧ F.germ U p hp t = y := by
  obtain ⟨V,hV,s,rfl⟩ := F.exists_germ_eq x
  obtain ⟨U,hle,hU,t,rfl⟩ := F.exists_le_germ_eq y hV
  exact ⟨U,hU,F.map (homOfLE hle).op s,t,F.germ_res_apply (homOfLE hle) p hU s,rfl⟩

/-- It suffices to produce representatives, with equality exactly after shrinking
the domain, that respect addition and multiplication. -/
theorem equiv (φ : ∀ (U : Opens Y) (_ : p ∈ U), F.obj (op U) → A)
    (hn : ∀ {U V : Opens Y} (i : U ⟶ V) (h : p ∈ U) (s : F.obj (op V)),
      φ U h (F.map i.op s) = φ V (i.le h) s)
    (hi : ∀ (U : Opens Y) (h : p ∈ U) (s t : F.obj (op U)), φ U h s = φ U h t →
      ∃ (V : Opens Y) (_ : p ∈ V) (i : V ⟶ U), F.map i.op s = F.map i.op t)
    (hs : ∀ b, ∃ (U : Opens Y) (h : p ∈ U) (s : F.obj (op U)), φ U h s = b)
    (ha : ∀ (U : Opens Y) (h : p ∈ U) (s t : F.obj (op U)), φ U h (s+t) = φ U h s + φ U h t)
    (hm : ∀ (U : Opens Y) (h : p ∈ U) (s t : F.obj (op U)), φ U h (s*t) = φ U h s * φ U h t) :
    ∃ e : F.stalk p ≃+* A, ∀ (U : Opens Y) (h : p ∈ U) (s : F.obj (op U)),
      e (F.germ U p h s) = φ U h s := by
  have ex (x : F.stalk p) : ∃ b, ∀ (U : Opens Y) (h : p ∈ U) (s : F.obj (op U)),
      F.germ U p h s = x → b = φ U h s := by
    obtain ⟨V,hV,t,rfl⟩ := F.exists_germ_eq x
    refine ⟨φ V hV t,?_⟩
    intro U h s he
    obtain ⟨W,hW,i,j,hst⟩ := F.germ_eq p h hV s t he
    rw [← hn j hW,← hn i hW,hst]
  choose g hg using ex
  have hg' (U : Opens Y) (h : p ∈ U) (s : F.obj (op U)) :
      g (F.germ U p h s) = φ U h s := hg _ _ _ _ rfl
  have hinj : Function.Injective g := by
    intro x y h
    obtain ⟨U,hU,s,t,rfl,rfl⟩ := common_section F p x y
    rw [hg',hg'] at h
    obtain ⟨V,hV,i,he⟩ := hi U hU s t h
    exact F.germ_ext V hV i i he
  have hsurj : Function.Surjective g := by
    intro b
    obtain ⟨U,hU,s,rfl⟩ := hs b
    exact ⟨_,hg' U hU s⟩
  refine ⟨{ toEquiv := Equiv.ofBijective g ⟨hinj,hsurj⟩
            map_add' := ?_
            map_mul' := ?_ },hg'⟩
  · intro x y
    change g (x*y) = g x * g y
    obtain ⟨U,hU,s,t,rfl,rfl⟩ := common_section F p x y
    rw [← map_mul,hg',hg',hg',hm]
  · intro x y
    change g (x+y) = g x + g y
    obtain ⟨U,hU,s,t,rfl,rfl⟩ := common_section F p x y
    rw [← map_add,hg',hg',hg',ha]

end Oka.StalkModel
