module

public import Oka.ClosedQuotientGerms
public import Oka.IdealFamilyLocal

/-! For locally generated families of ideals, membership, containment and equality hold on open sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {G : ∀ y : Y, Ideal (stalk S y)}

theorem membership (h : Local F) : OpenMembership F := by
  intro U y hy a k
  obtain ⟨V,hv,I,fI,v,hv'⟩ := h y
  let W := U ⊓ V
  have i : W ≤ U := inf_le_left
  have j : W ≤ V := inf_le_right
  have hw : y ∈ W := ⟨hy,hv⟩
  let w := fun l => ρ S j (v l)
  have e : germ S hw (ρ S i a) ∈ Nullstellensatz.generated w hw := by
    rw [← hv'.restrict j y hw,StalkRing.restrict]
    exact k
  obtain ⟨T,r,ht,c,d⟩ := (Nullstellensatz.combination hw w _).mp e
  filter_upwards [T.isOpen.mem_nhds ht] with z hz hx
  have t := (Nullstellensatz.combination (r hz) w (ρ S i a)).mpr ⟨T,r,hz,c,d⟩
  rw [← hv'.restrict j z (r hz),StalkRing.restrict] at t
  exact t

theorem nearby_le (g : Local G) (h : OpenMembership F) (k : G y ≤ F y) :
    ∀ᶠ z in 𝓝 y, G z ≤ F z := by
  obtain ⟨U,hy,I,fI,v,e⟩ := g y
  have s := Filter.eventually_all.mpr fun i => h hy (v i) (k (e.mem hy i))
  filter_upwards [U.isOpen.mem_nhds hy,s] with z hz t
  rw [e z hz,Nullstellensatz.generated,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact t i hz

theorem open_le (g : Local G) (h : OpenMembership F) : IsOpen {y | G y ≤ F y} :=
  isOpen_iff_mem_nhds.mpr fun _ k => nearby_le F g h k

theorem open_eq (g : Local G) (h : Local F) : IsOpen {y | G y = F y} := by
  rw [show {y | G y = F y} = {y | G y ≤ F y} ∩ {y | F y ≤ G y} from
    Set.ext fun _ => le_antisymm_iff]
  exact (open_le F g (membership F h)).inter (open_le G h (membership G g))
end Oka.Grauert.ClosedQuotient
