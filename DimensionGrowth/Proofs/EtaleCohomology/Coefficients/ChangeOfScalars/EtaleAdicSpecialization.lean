/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricSectionsExact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! The specialization used in Katz's Theorem 13 with rational ℓ-adic
coefficients. First form the higher direct images with constant coefficients
modulo ℓⁿ. Take inverse limits of their stalks at the two geometric points
individually, then extend scalars to ℚℓ. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleSpecialization

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "A" => ℤ_[ℓ]
local notation "m" => Ideal.span ({(ℓ : A)} : Set A)

/-- The coefficient tower begins at ℤℓ/ℓ and uses the quotient maps. -/
def coefficientTower : ℕᵒᵖ ⥤ ModuleCat.{0} A :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of A (A ⧸ m ^ (n+1))) fun n ↦
    ModuleCat.ofHom (Ideal.Quotient.factorₐ A
      (Ideal.pow_le_pow_right (Nat.le_succ (n+1)))).toLinearMap

variable {S X : Scheme.{0}} (f : X ⟶ S)

/-- The sheaves Rⁱf_* at all coefficient precisions, with their
transition maps induced by the coefficients on X. -/
def directImageTower (i : ℕ) : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology (ModuleCat.{0} A) :=
  coefficientTower ℓ ⋙ constantSheaf X.smallEtaleTopology _ ⋙
    ((etaleBaseChange f).sheafPushforwardContinuous (ModuleCat.{0} A)
      S.smallEtaleTopology X.smallEtaleTopology).rightDerived i

variable (D : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  {Φ Ψ Θ : S.smallEtaleTopology.Point}

/-- The integral and rational stalks use the same tower of finite-level sheaves. -/
abbrev adicStalk (P : S.smallEtaleTopology.Point) : ModuleCat.{0} ℤ_[ℓ] := limit (D ⋙ P.sheafFiber)

def adicStalkMap (u : Ψ ⟶ Φ) : adicStalk ℓ D Φ ⟶ adicStalk ℓ D Ψ :=
  lim.map (Functor.whiskerLeft D u.sheafFiber)

theorem adicStalkMap_projection (u : Ψ ⟶ Φ) (n : ℕᵒᵖ) :
    adicStalkMap ℓ D u ≫ limit.π (D ⋙ Ψ.sheafFiber) n =
      limit.π (D ⋙ Φ.sheafFiber) n ≫ u.sheafFiber.app (D.obj n) := by
  simp [adicStalkMap]

theorem adicStalkMap_comp (u : Ψ ⟶ Φ) (v : Θ ⟶ Ψ) :
    adicStalkMap ℓ D u ≫ adicStalkMap ℓ D v = adicStalkMap ℓ D (v ≫ u) := by
  simp only [adicStalkMap,GrothendieckTopology.Point.Hom.sheafFiber_comp,
    Functor.whiskerLeft_comp,Functor.map_comp]

abbrev rationalStalk (P : S.smallEtaleTopology.Point) :=
  (ModuleCat.extendScalars.{0,0,0} (algebraMap A ℚ_[ℓ])).obj (adicStalk ℓ D P)

def rationalStalkMap (u : Ψ ⟶ Φ) : rationalStalk ℓ D Φ ⟶ rationalStalk ℓ D Ψ :=
  (ModuleCat.extendScalars.{0,0,0} (algebraMap A ℚ_[ℓ])).map (adicStalkMap ℓ D u)

theorem rationalStalkMap_comp (u : Ψ ⟶ Φ) (v : Θ ⟶ Ψ) :
    rationalStalkMap ℓ D u ≫ rationalStalkMap ℓ D v = rationalStalkMap ℓ D (v ≫ u) := by
  rw [rationalStalkMap,rationalStalkMap,←Functor.map_comp,adicStalkMap_comp]
  rfl

/-- Surjections between finite stalks stay surjective on the integral inverse
limits. No surjectivity of the coefficient transition maps is needed. -/
theorem adicStalkMap_surjective (u : Ψ ⟶ Φ)
    [∀ n, Finite ((Φ.sheafFiber.obj (D.obj n) : ModuleCat.{0} A))]
    (h : ∀ n, Function.Surjective (u.sheafFiber.app (D.obj n))) :
    Function.Surjective (adicStalkMap ℓ D u) := by
  intro y
  let F := D ⋙ Φ.sheafFiber
  let G := D ⋙ Ψ.sheafFiber
  let a : F ⟶ G := Functor.whiskerLeft D u.sheafFiber
  let Y (n) := limit.π G n y
  let T : ℕᵒᵖ ⥤ Type := {
    obj n := {x : F.obj n // a.app n x = Y n}
    map := fun {i j} f ↦ ↾fun x ↦ ⟨F.map f x.val,by
      change (F.map f ≫ a.app j) x.val = Y j
      rw [a.naturality]
      change G.map f (a.app i x.val) = Y j
      rw [x.property]
      exact ConcreteCategory.congr_hom (limit.w G f) y⟩
    map_id := fun n ↦ by ext x; exact ConcreteCategory.congr_hom (F.map_id n) x.val
    map_comp := fun f g ↦ by ext x; exact ConcreteCategory.congr_hom (F.map_comp f g) x.val }
  have : ∀ n, Finite (T.obj n) := fun n ↦ inferInstanceAs (Finite {x : (Φ.sheafFiber.obj (D.obj n) : ModuleCat.{0} A) // _})
  have : ∀ n, Nonempty (T.obj n) := fun n ↦ ⟨⟨(h n (Y n)).choose,(h n (Y n)).choose_spec⟩⟩
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system T
  let x : (F ⋙ forget _).sections := ⟨fun n ↦ (s n).val,fun f ↦ congrArg Subtype.val (hs f)⟩
  let l := isLimitOfPreserves (forget (ModuleCat A)) (limit.isLimit F)
  refine ⟨(Types.isLimitEquivSections l).symm x,Concrete.limit_ext G _ _ fun n ↦ ?_⟩
  rw [←show ∀ z, (adicStalkMap ℓ D u ≫ limit.π G n) z = limit.π G n (adicStalkMap ℓ D u z) from fun _ ↦ rfl,
    adicStalkMap_projection]
  exact (congrArg (a.app n) (Types.isLimitEquivSections_symm_apply l x n)).trans (s n).property

/-- The finite-level surjection in the critical degree passes to rational coefficients. -/
theorem rationalStalkMap_surjective (u : Ψ ⟶ Φ)
    [∀ n, Finite ((Φ.sheafFiber.obj (D.obj n) : ModuleCat.{0} A))]
    (h : ∀ n, Function.Surjective (u.sheafFiber.app (D.obj n))) :
    Function.Surjective (rationalStalkMap ℓ D u) := by
  have := (ModuleCat.epi_iff_surjective _).mpr (adicStalkMap_surjective ℓ D u h)
  apply (ModuleCat.epi_iff_surjective _).mp
  dsimp only [rationalStalkMap]
  infer_instance

/-- In higher degrees an isomorphism at each finite precision induces an
isomorphism on rational stalks. -/
theorem rationalStalkMap_isIso (u : Ψ ⟶ Φ)
    (h : ∀ n, IsIso (u.sheafFiber.app (D.obj n))) : IsIso (rationalStalkMap ℓ D u) := by
  let a := Functor.whiskerLeft D u.sheafFiber
  have : ∀ n, IsIso (a.app n) := h
  have := NatIso.isIso_of_isIso_app a
  change IsIso ((ModuleCat.extendScalars (algebraMap A ℚ_[ℓ])).map (lim.map a))
  infer_instance

variable {R : CommRingCat.{0}} [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
  (j : Spec R ⟶ S) {K Ω : Type} [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (t : Spec (.of K) ⟶ Spec R)
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ t

/-- In degree i the specialization on rational higher-direct-image
stalks has image fixed by the local Galois group, at every prime ℓ. -/
theorem directImage_specialization_fixed (i : ℕ) (g : Gal(Ω/K)) :
    rationalStalkMap ℓ (directImageTower ℓ f i) (point j η) ≫
      rationalStalkMap ℓ (directImageTower ℓ f i) (galoisEnd j t g) =
      rationalStalkMap ℓ (directImageTower ℓ f i) (point j η) := by
  rw [rationalStalkMap_comp]
  exact congrArg (rationalStalkMap ℓ _) (genericEnd_comp_point j η _ (galois_over t g))

end DimensionGrowth.EtaleSpecialization
