module

public import Oka.SectionRingStalk
public import Oka.SectionRingContinuity

/-! Local ring homomorphisms compatible with a global algebra map are realized by a morphism into a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

variable {a : Obj Y →ₐ[ℂ] Obj X}
variable {j : TopCat.of X ⟶ TopCat.of Y}
variable {φ : ∀ x : X, Y.LocalRing (j x) →+* X.LocalRing x}

theorem compatible_extends (c : ∀ x, Compatible a x (j x) (φ x)) (K : IsStein Z.A)
    (i : Y ⟶ Z) (f : X ⟶ Z) (t : map f = a.comp (map i))
    (e : ∀ x, f.base x = i.base (j x)) : Extends f i j e φ := by
  intro x
  have z : (φ x).comp (i.stalkMap (j x)) = f.atPoint x (e x) := by
    refine germ_unique K ?_ (at_residue f x (e x)) ?_
    · intro r
      exact ((c x).values _).trans (i.residue _ r)
    intro s
    rw [RingHom.comp_apply,at_global,t,AlgHom.comp_apply]
    exact (congrArg (φ x) (pullAt_global i.lift (j x) s)).trans ((c x).sections _)
  exact DFunLike.congr_fun z

theorem compatible_data (H : IsStein Y.A) (c : ∀ x, Compatible a x (j x) (φ x)) :
    MorphismData j φ where
  values x := (c x).values
  constants x z := ((c x).sections (Y.scalars z)).trans
    (congrArg (global X.R x) (map_scalar a z))
  sections := by
    intro U s x
    have hx : j x.val ∈ U := x.property
    obtain ⟨n,i,b⟩ := coordinates_at H (j x.val)
    obtain ⟨f,t⟩ := (affine_bijective X _).surjective (a.comp (map i))
    have w (z : X) (s : Obj Y) : eval z (a s) = eval (j z) s :=
      (congrArg (X.residue z) ((c z).sections s).symm).trans ((c z).values _)
    have e (z : X) : f.base z = i.base (j z) :=
      base_comparison (euclidean_stein _) a (w z) i f t
    have h := compatible_extends c (euclidean_stein _) i f t e
    obtain ⟨r,hr⟩ := ((unramified_iff_onto i _).mp b) (germ Y.R hx s)
    obtain ⟨V,_,p,t,rfl⟩ := StalkRing.repr r (show i.base (j x.val) ∈ (⊤ : Opens (Coordinates.space (Fin n))) from trivial)
    have a := (pullAt_germ i.lift (j x.val) p t).symm.trans hr
    obtain ⟨Q,hq,k,l,m⟩ := StalkRing.common a
    have u : pre j Q ≤ pre f.base V := by
      intro y hy
      change f.base y ∈ V
      rw [e]
      exact k hy
    refine ⟨pre j Q,pre_le j l,hq,ρ X.R u (Transfer.pull f.lift.σ V t),fun y => ?_⟩
    have p' : i.base (j y.val) ∈ V := k y.property
    have s' : i.stalkMap (j y.val) (germ (Coordinates.space (Fin n)).R p' t) =
        germ Y.R (l (show j y.val ∈ Q from y.property)) s := by
      have a' := congrArg (germ Y.R (show j y.val ∈ Q from y.property)) m
      rw [StalkRing.restrict,StalkRing.restrict] at a'
      exact (pullAt_germ i.lift _ p' t).trans a'
    refine (StalkRing.restrict X.R u y.property _).trans ?_
    exact (pullAt_germ f.lift y.val (u y.property) t).symm.trans
      ((at_germ f y.val (e y.val) p' t).symm.trans
        ((h y.val _).symm.trans (congrArg (φ y.val) s')))

theorem realize_iff (H : IsStein Y.A) (a : Obj Y →ₐ[ℂ] Obj X) :
    (∃! f : X ⟶ Y, map f = a) ↔ RespectsPoints a := by
  constructor
  · rintro ⟨f,rfl,_⟩
    exact respects_map H f
  intro k
  obtain ⟨j,v⟩ := base_exists H a k
  choose φ c using fun x => (compatible_stalk H a (v x)).exists
  have h := compatible_data (j := j) (φ := φ) H c
  have t : map h.morphism = a := by
    ext s
    apply GermFamily.germ_ext
    intro x
    exact (pullAt_global h.morphism.lift x.val s).symm.trans
      ((DFunLike.congr_fun (h.stalkMap x.val) _).trans ((c x.val).sections s))
  exact ⟨h.morphism,t,fun f u => injective H X (u.trans t.symm)⟩
end Oka.Grauert.AnalyticSpace.SectionRing
