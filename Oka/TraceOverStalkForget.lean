module

public import Oka.TraceOverStalkMove

/-! The additive stalk of a module and its stalk formed in complex vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V : Opens Y} {p : Y}
variable (c : ℂ →+* Coeff S ⊤) {M : SheafOfModules.{0} S}

abbrev additive (M : SheafOfModules.{0} S) (p : Y) :=
  ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (under M).obj p)

def agerm (M : SheafOfModules.{0} S) (h : p ∈ U) : Sec M U →+ additive M p :=
  (TopCat.Presheaf.germ (under M).obj U p h).hom

theorem same_germ (h : p ∈ U) (k : p ∈ V) (s : Sec M U) (t : Sec M V) :
    agerm M h s = agerm M k t ↔ germ c M h s = germ c M k t := by
  constructor
  · intro e
    obtain ⟨W,hw,i,j,he⟩ := TopCat.Presheaf.germ_eq (under M).obj p h k s t e
    change rst M i.le s = rst M j.le t at he
    rw [← at_res c i.le hw s,← at_res c j.le hw t,he]
  · intro e
    obtain ⟨W,hw,i,j,he⟩ := common e
    exact TopCat.Presheaf.germ_ext (under M).obj W hw (homOfLE i) (homOfLE j) he

theorem exists_additive (z : G c M p) :
    ∃ t : additive M p, ∀ (U : Opens Y) (h : p ∈ U) (s : Sec M U),
      germ c _ h s = z → t = agerm M h s := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr z (show p ∈ (⊤ : Opens Y) from trivial)
  exact ⟨agerm M hu s,fun V hv t e => (same_germ c hu hv s t).mpr e.symm⟩

def forgetStalk (M : SheafOfModules.{0} S) (p : Y) : G c M p →+ additive M p where
  toFun z := (exists_additive c z).choose
  map_zero' := by
    have e := (exists_additive c (0 : G c M p)).choose_spec ⊤ trivial 0 (at_zero c _)
    exact e.trans (map_zero _)
  map_add' := by
    intro y z
    obtain ⟨U,_,hu,s,rfl⟩ := repr y (show p ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨V,i,hv,t,rfl⟩ := repr z hu
    rw [← at_res c i hv s,← at_add]
    rw [(exists_additive c _).choose_spec V hv (rst _ i s + t) rfl,
      (exists_additive c _).choose_spec V hv (rst _ i s) rfl,
      (exists_additive c _).choose_spec V hv t rfl,map_add]

theorem forget_germ (h : p ∈ U) (s : Sec M U) :
    forgetStalk c M p (germ c M h s) = agerm M h s :=
  (exists_additive c _).choose_spec U h s rfl

theorem forget_bijective (M : SheafOfModules.{0} S) (p : Y) :
    Function.Bijective (forgetStalk c M p) := by
  constructor
  · intro x y e
    obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨V,_,hv,t,rfl⟩ := repr y hu
    rw [forget_germ,forget_germ] at e
    exact (same_germ c hu hv s t).mp e
  · intro x
    obtain ⟨U,h,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq (under M).obj x
    exact ⟨_,forget_germ c h s⟩

def stalkEquiv (M : SheafOfModules.{0} S) (p : Y) : G c M p ≃+ additive M p :=
  AddEquiv.ofBijective _ (forget_bijective c M p)
end Oka.Grauert.TraceOver
