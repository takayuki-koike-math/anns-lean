module

public import Oka.HyperFiveComparison

/-! Three families of objects with adjacent maps and boundary maps. Exactness is a separate property, so one can test it after nonexact functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 149000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
open ComposableArrows
variable {D : Type u'} [Category.{v'} D] [Abelian D]

structure Row (C : Type u) [Category.{v} C] where
  a : ℤ → C
  b : ℤ → C
  c : ℤ → C
  f : ∀ n, a n ⟶ b n
  g : ∀ n, b n ⟶ c n
  δ : ∀ n m, n+1=m → (c n ⟶ a m)

variable (S T : Row C)

structure Row.Exact : Prop where
  left : ∀ n m (e : n+1=m), (mk₂ (S.δ n m e) (S.f m)).Exact
  middle : ∀ n, (mk₂ (S.f n) (S.g n)).Exact
  right : ∀ n m (e : n+1=m), (mk₂ (S.g n) (S.δ n m e)).Exact

omit [Abelian C] [Abelian D] in
def Row.map (F : C ⥤ D) : Row D where
  a n := F.obj (S.a n)
  b n := F.obj (S.b n)
  c n := F.obj (S.c n)
  f n := F.map (S.f n)
  g n := F.map (S.g n)
  δ n m e := F.map (S.δ n m e)

structure Ladder where
  left : ∀ n, S.a n ⟶ T.a n
  middle : ∀ n, S.b n ⟶ T.b n
  right : ∀ n, S.c n ⟶ T.c n
  fst : ∀ n, S.f n ≫ middle n = left n ≫ T.f n
  snd : ∀ n, S.g n ≫ right n = middle n ≫ T.g n
  edge : ∀ n m e, S.δ n m e ≫ left m = right n ≫ T.δ n m e

variable {S T} (d : Ladder S T) (s : S.Exact) (t : T.Exact)
include s t

theorem Ladder.middle_iso (n : ℤ) (a : ∀ i, IsIso (d.left i)) (c : ∀ i, IsIso (d.right i)) :
    IsIso (d.middle n) :=
  five _ _ _ _ _ (s.left (n-1) n (by omega)) (s.middle n) (s.right n (n+1) rfl)
    (t.left (n-1) n (by omega)) (t.middle n) (t.right n (n+1) rfl)
    (d.edge _ _ _) (d.fst n) (d.snd n) (d.edge _ _ _)
    (by infer_instance) (a _) (c _) (by infer_instance)

theorem Ladder.left_iso (n : ℤ) (b : ∀ i, IsIso (d.middle i)) (c : ∀ i, IsIso (d.right i)) :
    IsIso (d.left n) :=
  five _ _ _ _ _ (s.right (n-1) n (by omega)) (s.left (n-1) n (by omega)) (s.middle n)
    (t.right (n-1) n (by omega)) (t.left (n-1) n (by omega)) (t.middle n)
    (d.snd _) (d.edge _ _ _) (d.fst n) (d.snd n)
    (by infer_instance) (c _) (b _) (by infer_instance)

theorem Ladder.right_iso (n : ℤ) (a : ∀ i, IsIso (d.left i)) (b : ∀ i, IsIso (d.middle i)) :
    IsIso (d.right n) :=
  five _ _ _ _ _ (s.middle n) (s.right n (n+1) rfl) (s.left n (n+1) rfl)
    (t.middle n) (t.right n (n+1) rfl) (t.left n (n+1) rfl)
    (d.fst n) (d.snd n) (d.edge _ _ _) (d.fst _)
    (by infer_instance) (b _) (a _) (by infer_instance)
end Oka.Grauert.Hyper.Exchange
