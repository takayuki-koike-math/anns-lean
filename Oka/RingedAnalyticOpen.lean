module

public import Oka.RingedAnalyticChart
public import Oka.GermFamilyGlue

/-! Open immersions of ringed spaces are recognized by their stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}

namespace OpenChart

theorem injective_on (l : (P : Set Y) ⊆ Set.range f)
    (a : ∀ x, Function.Injective (scalar σ x)) : Function.Injective (pull σ P) := by
  intro s t h
  apply GermFamily.germ_ext
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := l hy
  apply a x
  rw [scalar_germ,scalar_germ,h]

theorem local_lift (i : Topology.IsOpenEmbedding f)
    (a : ∀ x, Function.Surjective (scalar σ x))
    (s : Coeff R (pre f P)) (y : P) (l : (P : Set Y) ⊆ Set.range f) :
    ∃ (Q : Opens Y) (k : Q ≤ P), y.val ∈ Q ∧
      ∃ t : Coeff S Q, pull σ Q t = ρ R (pre_le f k) s := by
  obtain ⟨y,h⟩ := y
  obtain ⟨x,rfl⟩ := l h
  obtain ⟨u,e⟩ := a x (germ R (show x ∈ pre f P from h) s)
  obtain ⟨D,m,d,t,rfl⟩ := StalkRing.repr u h
  rw [scalar_germ] at e
  obtain ⟨U,v,j,k,w⟩ := StalkRing.common e
  let Q : Opens Y := ⟨f '' U,i.isOpenMap _ U.isOpen⟩
  have g : Q ≤ D := by rintro _ ⟨z,hz,rfl⟩; exact j hz
  have r : pre f Q ≤ U := by
    intro z hz
    obtain ⟨p,hp,dz⟩ := hz
    exact i.injective dz ▸ hp
  refine ⟨Q,g.trans m,⟨x,v,rfl⟩,ρ S g t,?_⟩
  rw [← pull_res]
  exact (Transfer.rr r j _).symm.trans
    ((congrArg (ρ R r) w).trans (Transfer.rr r k _))

theorem of_stalk (i : Topology.IsOpenEmbedding f)
    (a : ∀ x, Function.Bijective (scalar σ x)) : OpenChart σ where
  embedding := i
  sections P l := by
    refine ⟨injective_on l (fun x => (a x).1),?_⟩
    intro s
    choose Q k e t h using fun y : P => local_lift i (fun x => (a x).2) s y l
    have z : TopCat.Presheaf.IsCompatible S.obj Q t := by
      intro y p
      change ρ S (inf_le_left : Q y ⊓ Q p ≤ Q y) (t y) = ρ S inf_le_right (t p)
      apply injective_on (P := Q y ⊓ Q p) (fun _ hz => l (k y hz.1)) (fun x => (a x).1)
      rw [← pull_res,← pull_res,h,h,Transfer.rr,Transfer.rr]
    obtain ⟨u,g,_⟩ := S.existsUnique_gluing' Q P (fun y => homOfLE (k y))
      (fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,e ⟨x,hx⟩⟩) t z
    refine ⟨u,?_⟩
    apply local_eq (SheafOfModules.unit R) (fun y => pre_le f (k y))
      (fun x hx => ⟨⟨f x,hx⟩,e ⟨f x,hx⟩⟩)
    intro y
    change ρ R (pre_le f (k y)) (pull σ P u) = ρ R (pre_le f (k y)) s
    rw [pull_res σ (k y),show ρ S (k y) u = t y from g y,h]

theorem criterion : OpenChart σ ↔ Topology.IsOpenEmbedding f ∧
    ∀ x, Function.Bijective (scalar σ x) :=
  ⟨fun h => ⟨h.embedding,h.stalk_bijective⟩,fun h => of_stalk h.1 h.2⟩

end OpenChart
end Oka.Grauert.Ringed
