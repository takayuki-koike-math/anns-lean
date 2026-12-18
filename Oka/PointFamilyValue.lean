module

public import Oka.PointFamilySheaf

/-! A map into discontinuous sections gives a linear map out of every stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PointFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} (d : ℂ →+* Coeff R ⊤)
variable {M N : SheafOfModules.{0} R}
variable (E : ∀ x : X, ModuleCat.{0} (StalkRing.stalk R x))

variable (x : X) (a : M ⟶ sheaf E)

def component (h : x ∈ U) : Sec M U →+ E x where
  toFun s := sections E U (action a U s) ⟨x,h⟩
  map_zero' := by rw [map_zero,map_zero]; rfl
  map_add' s t := by rw [map_add,map_add]; rfl

theorem component_res (i : V ≤ U) (h : x ∈ V) (s : Sec M U) :
    component E x a h (rst _ i s) = component E x a (i h) s := by
  change sections E V (action a V (rst _ i s)) ⟨x,h⟩ = _
  rw [action_res,sections_res]
  rfl

theorem defined (z : G d M x) :
    ∃ t : E x, ∀ (U : Opens X) (h : x ∈ U) (s : Sec M U),
      germ d _ h s = z → t = component E x a h s := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr z (show x ∈ (⊤ : Opens X) from trivial)
  refine ⟨component E x a hu s,fun V hv t e => ?_⟩
  obtain ⟨W,hw,i,j,he⟩ := common e
  rw [← component_res E x a j hw,← component_res E x a i hw t,he]

def value : G d M x →+ E x where
  toFun z := (defined d E x a z).choose
  map_zero' := by
    have e := (defined d E x a (0 : G d M x)).choose_spec ⊤ trivial 0 (at_zero d _)
    exact e.trans (map_zero _)
  map_add' := by
    intro y z
    obtain ⟨U,_,hu,s,rfl⟩ := repr y (show x ∈ (⊤ : Opens X) from trivial)
    obtain ⟨V,i,hv,t,rfl⟩ := repr z hu
    rw [← at_res d i hv s,← at_add]
    rw [(defined d E x a _).choose_spec V hv (rst _ i s + t) rfl,
      (defined d E x a _).choose_spec V hv (rst _ i s) rfl,
      (defined d E x a _).choose_spec V hv t rfl,map_add]

theorem evaluate (h : x ∈ U) (s : Sec M U) :
    value d E x a (germ d M h s) = component E x a h s :=
  (defined d E x a _).choose_spec U h s rfl

def atStalk :
    let _ := structureAt d M x
    G d M x →ₗ[StalkRing.stalk R x] E x :=
  let _ := structureAt d M x
  { toFun := value d E x a
    map_add' := map_add (value d E x a)
    map_smul' := by
      intro r z
      change value d E x a (act r z) = r • value d E x a z
      obtain ⟨U,h,r,s,rfl,rfl⟩ := representatives r z
      rw [act_germ,evaluate,evaluate]
      change sections E U (action a U (r • s)) ⟨x,h⟩ = _
      rw [map_smul]
      rfl }
end Oka.Grauert.PointFamily
