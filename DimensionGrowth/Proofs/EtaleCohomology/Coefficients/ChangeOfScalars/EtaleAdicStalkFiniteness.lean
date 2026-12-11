/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzStacksProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTwoPowerConstantVanishing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization

/-! Finiteness of a fixed degree of the Katz coefficient tower from the
single mod-ℓ cohomology group of the geometric fibre. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleSpecialization EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "V" => pullback f s
local notation "S" => (V).smallEtaleTopology
local notation "M" => ModuleCat.{0} ℤ_[ℓ]
local notation "P" => Scheme.pointSmallEtale s
local notation "levels" q:arg => directImageTower ℓ f q
local notation "A" => AddCommGrpCat.{0}
local notation "C" => constantSheaf (S) A
local notation "N" n:arg => (coefficientTower ℓ).obj (op n)
local notation "stalk" q:arg n:arg => (P).sheafFiber.obj ((levels q).obj (op n))

/-- At precision ℓ^(n+1) the original stalk is additively the ordinary étale
cohomology of the constant cyclic group on the actual geometric fibre. -/
def stalkCyclicCohomologyEquiv
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f) (n q : ℕ) :
    (stalk q n : M) ≃+ Sheaf.H.{0} ((C).obj (AddCommGrpCat.of (ZMod (ℓ^(n+1))))) q := by
  let F := constantSheaf X.smallEtaleTopology M
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  have : F.Additive := (constantSheafAdj _ _ t).left_adjoint_additive
  let α := stalkToFibre f (F.obj (N n)) s q
  have : IsIso α := stalkToFibre_isIso_of_stacks095T f s hf _ (ℓ^(n+1)) (pow_pos (Fact.out : ℓ.Prime).pos _)
    (coefficientAnnihilator_map F (coefficientTower_annihilator ℓ n)) q
  let T := (sheafSections (S) M).obj (op (baseObject (V)))
  let e := (asIso α) ≪≫ (T.rightDerived q).mapIso (arithmeticPullbackConstant M (pullback.fst f s) (N n))
  let G := (constantSheaf (S) M).obj (N n)
  let u : (forget₂ M A).obj (N n) ≅ AddCommGrpCat.of (ZMod (ℓ^(n+1))) :=
    (coefficientTowerResidue ℓ n).toAddCommGrpIso
  let c := constantUnderlyingAbelian (X := V) (N n) ≪≫ (C).mapIso u
  exact e.toLinearEquiv.toAddEquiv.trans ((EndpointOrthogonality.geometricModuleDerivedSections G q).addCommGroupIsoToAddEquiv.trans
    ((Sheaf.functorH.{0} (S) q).mapIso c).addCommGroupIsoToAddEquiv)

/-- One finite cohomology group modulo ℓ suffices for finiteness of all stalks
at the same geometric point and in the same degree. -/
theorem finite_stalkTower_of_prime
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f) (q : ℕ)
    (prime : Finite (Sheaf.H.{0} ((C).obj (AddCommGrpCat.of (ZMod ℓ))) q)) (n : ℕᵒᵖ) :
    Finite ((P).sheafFiber.obj ((levels q).obj n) : M) := by
  have := finite_constantPrimePowerCohomology (V) q ℓ prime n.unop
  exact Finite.of_equiv _ (stalkCyclicCohomologyEquiv f s ℓ hf n.unop q).toEquiv.symm

end DimensionGrowth.EtaleBaseChange
