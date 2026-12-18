module

public import Oka.CompactTraceExact
public import Oka.FibreStalkMap
public import Oka.GrauertProperCover
public import Oka.NaturalZeroth

/-! The restriction from a direct-image stalk to the inverse image on a fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

/-- Both conditions needed at a single base point. -/
structure ProperAt (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) : Prop where
  compact : IsCompact (Fiber f p)
  small : ∀ D : Opens X, Fiber f p ⊆ D → ∃ U : Opens Y, p ∈ U ∧ pre f U ≤ D

theorem of_proper (hf : IsProperMap f) : ProperAt f p :=
  ⟨hf.isCompact_preimage (isCompact_singleton (x := p)),
    fun _ i => neighbourhood hf (fun x => i x.property)⟩

abbrev trace (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (M : SheafOfModules.{0} R) :=
  CompactTrace.inv (Fiber f p) (under M)

abbrev sections (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (M : SheafOfModules.{0} R) :=
  ASec (trace f p M) ⊤

theorem contained (f : TopCat.of X ⟶ TopCat.of Y) (hu : p ∈ U) :
    Fiber f p ⊆ pre f U := by
  intro x hx
  change f x ∈ U
  rw [show f x = p from hx]
  exact hu

def restrict (hu : p ∈ U) : Sec (push σ M) U →+ sections f p M :=
  (CompactTrace.restrictTop (Fiber f p) (under M) (pre f U) (contained p f hu)).comp
    (upstairs σ M U).toAddMonoidHom

theorem restrict_res (i : V ≤ U) (hv : p ∈ V) (s : Sec (push σ M) U) :
    restrict σ p M hv (rst _ i s) = restrict σ p M (i hv) s :=
  CompactTrace.restrictTop_res (contained p f hv) (contained p f (i hv))
    (pre_le f i) (F := under M) (upstairs σ M U s)

theorem defined (w : G c (push σ M) p) :
    ∃ t : sections f p M, ∀ (U : Opens Y) (h : p ∈ U) (s : Sec (push σ M) U),
      germ c _ h s = w → t = restrict σ p M h s := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr w (show p ∈ (⊤ : Opens Y) from trivial)
  refine ⟨restrict σ p M hu s,fun V hv t e => ?_⟩
  obtain ⟨W,hw,i,j,he⟩ := common e
  rw [← restrict_res σ p M j hw,← restrict_res σ p M i hw t,he]

def toSections : G c (push σ M) p →+ sections f p M where
  toFun x := (defined σ c p M x).choose
  map_zero' := by
    have e := (defined σ c p M 0).choose_spec ⊤ trivial 0 (at_zero c _)
    exact e.trans (map_zero _)
  map_add' := by
    intro x y
    obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨V,i,hv,t,rfl⟩ := repr y hu
    rw [← at_res c i hv s,← at_add]
    rw [(defined σ c p M _).choose_spec V hv (rst _ i s + t) rfl,
      (defined σ c p M _).choose_spec V hv (rst _ i s) rfl,
      (defined σ c p M _).choose_spec V hv t rfl,map_add]

theorem toSections_germ (hu : p ∈ U) (s : Sec (push σ M) U) :
    toSections σ c p M (germ c _ hu s) = restrict σ p M hu s :=
  (defined σ c p M _).choose_spec U hu s rfl
end Oka.Grauert.ProperBase
