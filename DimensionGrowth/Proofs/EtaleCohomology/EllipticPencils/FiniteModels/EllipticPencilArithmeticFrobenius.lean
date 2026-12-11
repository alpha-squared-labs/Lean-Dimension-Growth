/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticCoverAction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactAdic

/-! Geometric Frobenius on the cohomology of the arithmetic pencil:
extend the finite torsion dual by zero over the ground field, pull
it back to the geometric projective line, and take cohomology. The
deck action commutes with every transition and specializes at the
specified additive character. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

variable {S : Scheme.{0}}
  (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}) [F.Additive]
  {R T : Type} [CommRing R] [CommRing T]

/-- Any additive realization of a module sheaf retains its scalars. -/
def realizedScalars (G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) :
    R →+* AddMonoid.End (F.obj (underlyingAbelian G)) where
  toFun r := (F.map (coefficientEnd G r).asHom).hom
  map_one' := by ext x; simp; rfl
  map_mul' r s := by ext x; simp; rfl
  map_zero' := by ext x; simp; rfl
  map_add' r s := by ext x; simp; rfl

def realizedModule (G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) : ModuleCat.{0} R :=
  letI := Module.compHom (F.obj (underlyingAbelian G)) (realizedScalars F G)
  ModuleCat.of R (F.obj (underlyingAbelian G))

/-- Naturality for multiplication by a finite or integral coefficient
is sufficient for semilinearity on these cohomology groups. -/
def realizedModuleMap (h : R →+* T)
    {G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)} {G' : Sheaf S.smallEtaleTopology (ModuleCat.{0} T)}
    (v : G ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G') :
    realizedModule F G →ₛₗ[h] realizedModule F G' where
  __ := (F.map (underlyingCoefficientMap h v)).hom
  map_smul' r x := by
    have e := F.congr_map (coefficientEnd_naturality h v r)
    simp only [Functor.map_comp] at e
    exact ConcreteCategory.congr_hom e x

def realizedModuleAction (u : F ⟶ F) (G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) :
    Module.End R (realizedModule F G) where
  __ := (u.app (underlyingAbelian G)).hom
  map_smul' r x := ConcreteCategory.congr_hom (u.naturality (coefficientEnd G r).asHom) x

theorem realizedModuleMap_action (u : F ⟶ F) (h : R →+* T)
    {G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)} {G' : Sheaf S.smallEtaleTopology (ModuleCat.{0} T)}
    (v : G ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G')
    (x : realizedModule F G) :
    realizedModuleAction F u G' (realizedModuleMap F h v x) =
      realizedModuleMap F h v (realizedModuleAction F u G x) :=
  ConcreteCategory.congr_hom (u.naturality (underlyingCoefficientMap h v)) x

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "π₀" => pencilLineProjection k
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "D" n => torsionTwistedDual m d e n k
set_option quotPrecheck false in
local notation "levelSheafAt" n => Functor.obj (extensionByZero (C).j (Level k n)) (D n)
set_option quotPrecheck false in
local notation "H" j => arithmeticPullback π₀ AddCommGrpCat ⋙ Sheaf.functorH.{0} _ j
local notation "Fr" => pencilLineConstantIso (geometricConstantFrobenius k)
local notation "ov" => pencilLineConstantIso_projection (geometricConstantFrobenius k)

abbrev arithmeticCompactLevel (n j : ℕ) : ModuleCat.{0} (Integral k) :=
  (ModuleCat.restrictScalars (modPow k n)).obj (realizedModule (H j) (levelSheafAt n))

def arithmeticCompactStep (n j : ℕ) :
    arithmeticCompactLevel m d e (n+1) j ⟶ arithmeticCompactLevel m d e n j := by
  let h := reduce k n.le_succ
  let v := extendCoefficientMap (C).j h (torsionTwistedDualReduction k m d e n)
  let map := realizedModuleMap (H j) h v
  exact ModuleCat.ofHom (X := arithmeticCompactLevel m d e (n+1) j)
    (Y := arithmeticCompactLevel m d e n j) {
    toFun := fun x ↦ map x
    map_add' := map.map_add
    map_smul' := fun r x ↦ (map.map_smulₛₗ (modPow k (n+1) r) x).trans
      (congrArg (fun s : Level k n ↦ s • map x) (DFunLike.congr_fun (reduce_comp_modPow k n.le_succ) r)) }

abbrev arithmeticCompactDiagram (j : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k) :=
  Functor.ofOpSequence (X := fun n ↦ arithmeticCompactLevel m d e n j)
    fun n ↦ arithmeticCompactStep m d e n j

/-- Each finite-level endomorphism is the pullback by the inverse
q-power action on constants with its arithmetic coefficient descent. -/
def arithmeticCompactLevelFrobenius (n j : ℕ) :
    arithmeticCompactLevel m d e n j ⟶ arithmeticCompactLevel m d e n j :=
  (ModuleCat.restrictScalars (modPow k n)).map (ModuleCat.ofHom
    (X := realizedModule (H j) (levelSheafAt n)) (Y := realizedModule (H j) (levelSheafAt n))
    (realizedModuleAction (H j) (deckCohomology π₀ (Fr) ov j) (levelSheafAt n)))

theorem arithmeticCompactStep_frobenius (n j : ℕ) :
    arithmeticCompactStep m d e n j ≫ arithmeticCompactLevelFrobenius m d e n j =
      arithmeticCompactLevelFrobenius m d e (n+1) j ≫ arithmeticCompactStep m d e n j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact realizedModuleMap_action (H j) (deckCohomology π₀ (Fr) ov j) (reduce k n.le_succ)
    (G := levelSheafAt (n+1)) (G' := levelSheafAt n)
    (extendCoefficientMap (C).j (reduce k n.le_succ) (torsionTwistedDualReduction k m d e n)) x

def arithmeticCompactTowerFrobenius (j : ℕ) :
    arithmeticCompactDiagram m d e j ⟶ arithmeticCompactDiagram m d e j :=
  NatTrans.ofOpSequence (F := arithmeticCompactDiagram m d e j) (G := arithmeticCompactDiagram m d e j)
    (fun n ↦ arithmeticCompactLevelFrobenius m d e n j) fun n ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact arithmeticCompactStep_frobenius m d e n j

abbrev arithmeticCompactGroup (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℕ) : ModuleCat.{0} Coeff :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (arithmeticCompactDiagram m d e j))

/-- Projection to each finite precision recovers its cohomological
pullback before characteristic-zero scalar extension. -/
theorem arithmeticCompactFrobenius_projection (j n : ℕ) :
    lim.map (arithmeticCompactTowerFrobenius m d e j) ≫ limit.π (arithmeticCompactDiagram m d e j) (op n) =
      limit.π (arithmeticCompactDiagram m d e j) (op n) ≫ arithmeticCompactLevelFrobenius m d e n j :=
  limMap_π (arithmeticCompactTowerFrobenius m d e j) (op n)

/-- Global geometric Frobenius on the character specialization of the
inverse limit of the geometric finite-level cohomology groups. -/
def arithmeticCompactFrobenius (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℕ) :
    Module.End Coeff (arithmeticCompactGroup m d e ι ψ j) :=
  ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map
    (lim.map (arithmeticCompactTowerFrobenius m d e j))).hom

end DimensionGrowth.FixedSquareEllipticOpen
