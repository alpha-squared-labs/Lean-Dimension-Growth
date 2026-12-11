/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! Division in inverse sequences whose adjacent transition and injection
compose to a fixed scalar in either order. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

set_option quotPrecheck false
namespace DimensionGrowth.CohomologyTower
variable {R : Type} [CommRing R] {V : ℕ → ModuleCat.{0} R}
  (r : ∀ n, V (n+1) ⟶ V n)
local notation "D" => Functor.ofOpSequence (C := ModuleCat.{0} R) (X := V) r

/-- Reduction from a positive precision to precision one. -/
def toFirst (n : ℕ) : V (n+1) ⟶ V 1 :=
  match n with
  | 0 => 𝟙 _
  | j+1 => r (j+1) ≫ toFirst j

theorem projection_step (x : ↑(limit D)) (n : ℕ) :
    r n (limit.π D (op (n+1)) x) = limit.π D (op n) x := by
  have w := limit.w D (homOfLE n.le_succ).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at w
  exact ConcreteCategory.congr_hom w x

theorem projection_toFirst (x : ↑(limit D)) (n : ℕ) :
    toFirst (V := V) r n (limit.π D (op (n+1)) x) = limit.π D (op 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toFirst (V := V) r n (r (n+1) (limit.π D (op (n+1+1)) x)) = _
    rw [projection_step,ih]

/-- A compatible family reducing to zero at precision one admits division
by the scalar in the entire inverse limit. The transition maps on the
tower need not be surjective. -/
theorem exists_division (a : ℕ) (u : ∀ n, V n →ₗ[R] V (n+1))
    (inj : ∀ n, Function.Injective (u n))
    (ur : ∀ n (x : V (n+1)), u n (r n x) = a • x)
    (ru : ∀ n (x : V n), r n (u n x) = a • x)
    (lift : ∀ n (x : V (n+1)), toFirst (V := V) r n x = 0 → ∃ y, u n y = x)
    (x : ↑(limit D)) (hx : limit.π D (op 1) x = 0) :
    ∃ y : ↑(limit D), a • y = x := by
  choose y hy using fun n ↦ lift n (limit.π D (op (n+1)) x) ((projection_toFirst (V := V) r x n).trans hx)
  have wy (n : ℕ) : r n (y (n+1)) = y n := inj n (by
    rw [ur,← ru (n+1),hy,projection_step,hy])
  let C : Cone D := {
    pt := ModuleCat.of R R
    π := NatTrans.ofOpSequence (F := (Functor.const _).obj (ModuleCat.of R R)) (G := D)
      (fun n ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R (V n) (y n))) (fun n ↦ by
        rw [Functor.ofOpSequence_map_homOfLE_succ]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (c : R)
        change c • y n = r n (c • y (n+1))
        rw [map_smul,wy]) }
  let b : ↑(limit D) := limit.lift D C 1
  have hb (n : ℕ) : limit.π D (op n) b = y n :=
    (ConcreteCategory.congr_hom (limit.lift_π C (op n)) (1:R)).trans
      (LinearMap.toSpanSingleton_apply_one R (V n) (y n))
  refine ⟨b,Concrete.limit_ext D _ _ fun n ↦ ?_⟩
  change limit.π D (op n.unop) (a • b) = _
  rw [map_nsmul,hb]
  exact (ru n.unop (y n.unop)).symm.trans
    ((congrArg (r n.unop) (hy n.unop)).trans (projection_step r x n.unop))

end DimensionGrowth.CohomologyTower
