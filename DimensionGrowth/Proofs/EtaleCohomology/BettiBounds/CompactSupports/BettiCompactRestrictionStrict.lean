/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.CategoryTheory.Abelian.StrictLAdicTower
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! Levelwise maps of strict finite towers are intrinsically compatible with
scalar quotients. Finite inverse systems give a compatible choice even when
the original maps were obtained by choosing separate Poincaré traces. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower CategoryTheory.Preadditive Opposite
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
universe u
variable {R : Type} [CommRing R] (P Q : ℕᵒᵖ ⥤ ModuleCat.{u} R)
  {ℓ : ℕ} (hP : IsStrict P ℓ) (hQ : IsStrict Q ℓ) (m : ℕ)
local notation "π" T:arg n:arg => towerMap T (Nat.le_succ n)
local notation "maps" n:arg => { f : towerObj P n ⟶ towerObj Q n // ∀ y, ∃ x, f x = m • y }

include hP hQ in
private theorem descendStrict (n : ℕ) (f : maps (n+1)) :
    ∃ g : maps n, π P n ≫ g.val = f.val ≫ π Q n := by
  let w := f.val ≫ π Q n
  have wz : (ℓ^(n+1) • 𝟙 _) ≫ w = 0 := by
    rw [nsmul_comp,Category.id_comp,← Category.comp_id w,← comp_nsmul,hQ.annihilated n,comp_zero]
  let g := (hP.isCokernel n).desc (CokernelCofork.ofπ w wz)
  have eqg : π P n ≫ g = w := (hP.isCokernel n).fac _ WalkingParallelPair.one
  refine ⟨⟨g,fun y ↦ ?_⟩,eqg⟩
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (π Q n)).mp (hQ.epi n) y
  obtain ⟨x,hx⟩ := f.property z
  exact ⟨(π P n) x,(ConcreteCategory.congr_hom eqg x).trans (by simp [w,hx])⟩

include hP hQ in
/-- Coherent maps of strict towers with a uniform bound on every cokernel. -/
theorem strictTowerMap_of_levels [∀ i, Finite (P.obj i)] [∀ i, Finite (Q.obj i)]
    (levels : ∀ n, ∃ f : towerObj P n ⟶ towerObj Q n, ∀ y, ∃ x, f x = m • y) :
    ∃ f : P ⟶ Q, ∀ i (y : Q.obj i), ∃ x, f.app i x = m • y := by
  let down (n : ℕ) (f : maps (n+1)) := (descendStrict P Q hP hQ m n f).choose
  let D := Functor.ofOpSequence (C := Type u) (X := fun n ↦ maps n) (fun n ↦ ↾(down n))
  have (j : ℕᵒᵖ) : Finite (D.obj j) := by
    have : Finite (towerObj P j.unop ⟶ towerObj Q j.unop) :=
      Finite.of_injective (fun f : towerObj P j.unop ⟶ towerObj Q j.unop ↦ (fun x ↦ f x))
        (fun _ _ h ↦ ConcreteCategory.hom_ext _ _ (congrFun h))
    exact inferInstanceAs (Finite (maps j.unop))
  have (j : ℕᵒᵖ) : Nonempty (D.obj j) := ⟨⟨_,(levels j.unop).choose_spec⟩⟩
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system D
  let t (n : ℕ) : maps n := s (op n)
  refine ⟨NatTrans.ofOpSequence (fun n ↦ (t n).val) (fun n ↦ ?_), fun i ↦ (t i.unop).property⟩
  have w := @hs (op (n+1)) (op n) (homOfLE n.le_succ).op
  dsimp only [D] at w
  rw [Functor.ofOpSequence_map_homOfLE_succ] at w
  change down n (t (n+1)) = t n at w
  rw [← w]
  exact (descendStrict P Q hP hQ m n (t (n+1))).choose_spec

/-- A uniform multiple of every compatible target family lifts through a
compatible map of towers as soon as it lifts separately at every finite level. -/
theorem limitMap_surjectiveMultiple [∀ i, Finite (P.obj i)] (m : ℕ) (f : P ⟶ Q)
    (levels : ∀ i (y : Q.obj i), ∃ x, f.app i x = m • y) (y : ↑(limit Q)) :
    ∃ x, (lim.map f) x = m • y := by
  let T : ℕᵒᵖ ⥤ Type u := {
    obj i := {x : P.obj i // f.app i x = m • limit.π Q i y}
    map := fun {i j} g ↦ ↾fun x ↦ ⟨P.map g x.val,by
      rw [NatTrans.naturality_apply f, x.property, map_nsmul]
      exact congrArg (m • ·) (ConcreteCategory.congr_hom (limit.w Q g) y)⟩
    map_id := fun i ↦ by ext x; exact ConcreteCategory.congr_hom (P.map_id i) x.val
    map_comp := fun u v ↦ by ext x; exact ConcreteCategory.congr_hom (P.map_comp u v) x.val }
  have : ∀ i, Finite (T.obj i) := fun i ↦ inferInstanceAs (Finite {x : P.obj i // _})
  have : ∀ i, Nonempty (T.obj i) := fun i ↦ ⟨⟨_,(levels i _).choose_spec⟩⟩
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system T
  let a : (P ⋙ forget _).sections := ⟨fun i ↦ (s i).val,fun g ↦ congrArg Subtype.val (hs g)⟩
  let l := isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit P)
  refine ⟨(Types.isLimitEquivSections l).symm a,Concrete.limit_ext Q _ _ fun i ↦ ?_⟩
  rw [map_nsmul]
  change (lim.map f ≫ limit.π Q i) _ = _
  change (limMap f ≫ limit.π Q i) _ = _
  rw [limMap_π]
  exact (congrArg (f.app i) (Types.isLimitEquivSections_symm_apply l a i)).trans (s i).property

end DimensionGrowth.BettiPhaseGraph
