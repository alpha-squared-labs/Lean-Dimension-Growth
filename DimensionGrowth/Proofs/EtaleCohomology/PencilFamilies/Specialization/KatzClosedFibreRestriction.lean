/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzStacksProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConnectiveRestriction
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzGeometricTraitFibre
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Closed-fibre restriction on the completed pencil with its actual residue-field identification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleBaseChange EtaleCompactSections EtaleSpecialization EtaleNearbyCycles DerivedCategory
attribute [local instance] traitHenselian traitResidueClosed HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of (_root_.Polynomial k))) (t : Ω)
local notation "fT" => pullback.snd π (trait (k := k) t)
local notation "r" => pencilFieldParameter (k := k) t
local notation "closed" => traitClosedParameter (Ω := Ω)
local notation "total" => pullback π (trait (k := k) t)
local notation "M" => ModuleCat.{0} R
local notation "j" => pullback.snd (traitGenericParameter (Ω := Ω)).hom (fT)
local notation "pb" z:arg => arithmeticPullback z M

omit [IsAlgClosed Ω] in
/-- The named special member is the cartesian fibre of the family over the completed trait. -/
theorem traitSpecialMember_isPullback :
    IsPullback (traitSpecialMember π t) (pullback.snd π (r)) (fT) (closed) := by
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback π (trait (k := k) t))
  rw [traitClosedParameter_comp, pullback.lift_fst]
  exact IsPullback.of_hasPullback π (r)

/-- Closed-fibre restriction in ordinary cohomology on the completed pencil. -/
theorem traitSpecialMember_sections_isIso
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} (fT))
    (F : Sheaf (total).smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ) :
    IsIso (derivedSectionsPullback (traitSpecialMember π t) F q) := by
  let e := Scheme.Spec.mapIso (PowerSeries.residueFieldOfPowerSeries (k := Ω)).toCommRingCatIso.op
  exact derivedSectionsPullback_closed_isIso_of_stacks095T (closed) e rfl (fT) _ _
    (traitSpecialMember_isPullback π t) hf F N pos ann q

/-- Proper base change on the completed trait gives the actual restriction of the
generic direct-image complex to the special member in every nonnegative degree. -/
theorem traitSpecialMember_nearbyRestriction_bijective
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} (fT))
    (G : Sheaf (pullback (traitGenericParameter (Ω := Ω)).hom (fT)).smallEtaleTopology M)
    (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 G = 0) (q : ℕ) :
    Function.Bijective (hypercohomologyRestriction (traitSpecialMember π t) q (directImageComplex (j) G)) := by
  let K := directImageComplex (j) G
  apply restriction_bijective_of_connective _ K q (by dsimp [K, directImageComplex]; infer_instance)
  intro m hm _ n
  lift m to ℕ using hm
  let H := (homologyFunctor (Sheaf (total).smallEtaleTopology M) (m:ℤ)).obj (Q.obj K)
  have : ((push (j) R).rightDerived m).Additive :=
    (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (push (j) R)).additive m
  let e := directImageHomology (j) G m ≪≫ ((homologyFunctorFactors _ (m:ℤ)).app K).symm
  exact traitSpecialMember_sections_isIso π t hf H N pos (coefficientAnnihilator_epi e.hom
    (coefficientAnnihilator_map ((push (j) R).rightDerived m) ann)) n

/-- The two applications of proper base change, on the pencil and over the completed trait,
give the specialization range comparison without an extra hypercohomology assumption. -/
theorem specializationAt_range_of_pencil_and_trait_baseChange
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} π)
    (ht : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} (fT))
    (F : Sheaf Y.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ) :
    let s := (specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F)
    let g := globalSpecialization (j) (traitSpecialMember π t) ((pb (pullback.fst π (trait (k := k) t))).obj F) q
    (Function.Surjective s ↔ Function.Surjective g) ∧ (Function.Bijective s ↔ Function.Bijective g) :=
  specializationAt_range_of_stacks095T π t hf F N pos ann q
    (traitSpecialMember_nearbyRestriction_bijective π t ht _ N pos
      (coefficientAnnihilator_map (pb (j)) (coefficientAnnihilator_map (pb (pullback.fst π (trait (k := k) t))) ann)) q)

section Adic
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ℤ_[ℓ]
local notation "coeff" n:arg => (coefficientTower ℓ).obj n
local notation "specialize" => specializationAt (k := k) t
local notation "closedPt" => closedEtalePoint (k := k) t
local notation "levels" q:arg => directImageTower ℓ π q
local notation "global" n:arg q:arg => globalSpecialization (j) (traitSpecialMember π t)
  ((constantSheaf (total).smallEtaleTopology (ModuleCat.{0} Λ)).obj (coeff n)) (q : ℤ)

/-- At every finite precision the specialization range on the original tower
equals the range of the geometric specialization of the completed pencil. -/
theorem specializationAt_finiteLevel_range
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} π)
    (ht : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} (fT)) (n : ℕᵒᵖ) (q : ℕ) :
    let s := (specialize).sheafFiber.app ((levels q).obj n)
    (Function.Surjective s ↔ Function.Surjective (global n q)) ∧
      (Function.Bijective s ↔ Function.Bijective (global n q)) := by
  let S := constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)
  let tY : IsTerminal (baseObject Y) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  have : S.Additive := (constantSheafAdj _ _ tY).left_adjoint_additive
  have eq := specializationAt_range_of_pencil_and_trait_baseChange π t hf ht (S.obj (coeff n))
    (ℓ^(n.unop+1)) (pow_pos (Fact.out : ℓ.Prime).pos _) (coefficientAnnihilator_map S (coefficientTower_annihilator ℓ n.unop)) q
  have cert := traitSpecializationRange_originalConstant π t (coeff n) (q:ℤ)
  exact ⟨eq.1.trans cert.1, eq.2.trans cert.2⟩

/-- The geometric range on the completed pencil at its original reduction maps
gives the rational stalk specialization range. Only the critical source stalks need be finite. -/
theorem rationalSpecializationAt_range_of_trait
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} π)
    (ht : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} (fT)) (b : ℕ)
    (finite : ∀ n, Finite ((closedPt).sheafFiber.obj ((levels b).obj n) : ModuleCat.{0} Λ))
    (crit : ∀ n : ℕᵒᵖ, Function.Surjective (global n b))
    (above : ∀ (n : ℕᵒᵖ) (q : ℕ), b < q → Function.Bijective (global n q)) :
    Function.Surjective (rationalStalkMap ℓ (levels b) (specialize)) ∧
      ∀ q : ℕ, b < q → IsIso (rationalStalkMap ℓ (levels q) (specialize)) := by
  refine ⟨rationalStalkMap_surjective ℓ _ _ (fun n ↦
    (specializationAt_finiteLevel_range π t ℓ hf ht n b).1.mpr (crit n)), fun q hq ↦ ?_⟩
  exact rationalStalkMap_isIso ℓ _ _ fun n ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
    ((specializationAt_finiteLevel_range π t ℓ hf ht n q).2.mpr (above n q hq))

end Adic
end DimensionGrowth.Katz.ProjectivePencil
