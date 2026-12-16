module

public import Oka.LerayConvexity
public import Oka.ComplexStalkExact
public import Oka.AdicFiniteSupport

/-! A module supported on any closed discrete set has sections equal to the product of the actual stalks. No finiteness of the index set is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {U V : Opens Y} {E L : Set Y} {p : Y}

def evaluate (M : SheafOfModules.{0} S) (E : Set Y) :
    let _ := sectionsModule c M
    Sec M ⊤ →ₗ[ℂ] ((p : E) → G c M p.val) :=
  let _ := sectionsModule c M
  LinearMap.pi (fun p => globalMap c p.val M)

theorem eval_injective (h : moduleSupport M ⊆ E) :
    let _ := sectionsModule c M
    Function.Injective (evaluate c M E) := by
  let _ := sectionsModule c M
  rw [injective_iff_map_eq_zero]
  intro x hx
  have t (p : Y) : germ c M (show p ∈ (⊤ : Opens Y) from trivial) x = 0 := by
    by_cases hp : p ∈ E
    · exact congrFun hx ⟨p,hp⟩
    exact germ_zero c (fun hm => hp (h hm)) _
  choose V hv i hz using fun p => vanishes (t p)
  apply local_eq _ i (fun p _ => ⟨p,hv p⟩)
  intro p
  rw [rst_zero,hz]

theorem realize (h : moduleSupport M ⊆ E) (d : Remmert.Isolated E)
    (v : ∀ p : Y, G c M p) :
    ∃ t : Sec M ⊤, ∀ p : Y, germ c M (show p ∈ (⊤ : Opens Y) from trivial) t = v p := by
  have loc (p : Y) :
      ∃ (V : Opens Y) (hp : p ∈ V) (s : Sec M V),
        (∀ y ∈ V, y ∈ E → y = p) ∧ germ c M hp s = v p := by
    obtain ⟨W,i,ho,hp⟩ := mem_nhds_iff.mp (d p)
    obtain ⟨U,j,hu,s,e⟩ := repr (v p) (show p ∈ (⟨W,ho⟩ : Opens Y) from hp)
    exact ⟨U,hu,s,fun _ hy => i (j hy),e⟩
  choose V hv s i e using loc
  have eq (p q : Y) (W : Opens Y) (k : W ≤ V p) (l : W ≤ V q) :
      rst M k (s p) = rst M l (s q) := by
    by_cases he : p = q
    · subst q
      rfl
    have t : W ≤ offSupport M := fun y hy hm =>
      he ((i p y (k hy) (h hm)).symm.trans (i q y (l hy) (h hm)))
    exact (zero_off M t _).trans (zero_off M t _).symm
  obtain ⟨t,ht⟩ := rr_glue (under M) (W := ⊤) V (fun _ => le_top)
    (fun p _ => ⟨p,hv p⟩) s eq
  refine ⟨t,fun p => ?_⟩
  exact (at_res c le_top (hv p) (show Sec M ⊤ from t)).symm.trans
    ((congrArg (germ c M (hv p)) (ht p)).trans (e p))

theorem eval_surjective (h : moduleSupport M ⊆ E) (d : Remmert.Isolated E) :
    let _ := sectionsModule c M
    Function.Surjective (evaluate c M E) := by
  let _ := sectionsModule c M
  dsimp only
  intro v
  let w (p : Y) := if hp : p ∈ E then v ⟨p,hp⟩ else 0
  obtain ⟨t,ht⟩ := realize c h d w
  exact ⟨t,funext fun p => (ht p.val).trans (dite_eq_left p.property)⟩

def sections (h : moduleSupport M ⊆ E) (d : Remmert.Isolated E) :
    let _ := sectionsModule c M
    Sec M ⊤ ≃ₗ[ℂ] ((p : E) → G c M p.val) :=
  let _ := sectionsModule c M
  LinearEquiv.ofBijective (evaluate c M E) ⟨eval_injective c h,eval_surjective c h d⟩
end Oka.Grauert.Exceptional
