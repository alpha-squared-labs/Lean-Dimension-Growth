/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPresentedGraphBound

/-! Coordinates of the actual immersion of a reduced equation model
into the original affine coefficient chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

abbrev reducedEquationRing {K : Type} [Field K] {m : ℕ} (F : Finset (Poly K m)) :=
  Poly K m ⧸ (Ideal.span (F : Set (Poly K m))).radical

abbrev equationCoordinate {K : Type} [Field K] {m : ℕ} (F : Finset (Poly K m)) (i : Fin m) :
    reducedEquationRing F := Ideal.Quotient.mk _ (X i)

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (S : Set (Vec K n)) (P Q : Poly K n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "π" => projection S P Q
variable {B : Type} [CommRing B] [Algebra K B]
variable (f : fourierComponentRing S →ₐ[K] B)
local notation "g" => Spec.map (CommRingCat.ofHom f.toRingHom)
local notation "j" => (g) ≫ inv (π)
variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]
variable (a : Finset (Poly K (n+2))) (v : Fin a.card → Bool)
local notation "z" => polynomialVanishingProfile a v
local notation "F" => patternEquations a (z)
local notation "R" => reducedEquationRing (F)
variable (inside : {p | primePattern (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) a p = polynomialVanishingProfile a v} ⊆
    Set.range (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ inv (projection S P Q)))
variable (points : ∀ x, zeroPattern a x = polynomialVanishingProfile a v → x ∈ graph S (fun y ↦ eval y P) (fun y ↦ eval y Q))
local notation "u" => presentedStratumImmersion (G) (j) a v inside points
local notation "r" => reducedPatternMap a (z) (G) (polynomialStratum_pattern (G) (j) a v).1 points

/-- Forgetting the inverse coordinate and projecting the graph agrees
with the morphism to the original affine closure at the ring level. -/
theorem presentedCoordinates_base (b : A) :
    (Spec.preimage (u)).hom (f b) = (r) (projectionPull S P Q b) := by
  have fac : (u) ≫ (g) = Spec.map (CommRingCat.ofHom (r).toRingHom) ≫ (π) := by
    simpa only [Category.assoc,IsIso.inv_hom_id,Category.comp_id] using
      congrArg (· ≫ (π)) (presentedStratum_fac (G) (j) a v inside points)
  have e := congrArg Spec.preimage fac
  simp only [Spec.preimage_comp,projection,Spec.preimage_map] at e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) b


theorem presentedCoordinates_scalar (c : K) :
    (Spec.preimage (u)).hom (algebraMap K B c) = algebraMap K (R) c := by
  rw [← f.commutes c,presentedCoordinates_base S P Q f a v inside points,
    AlgHom.commutes,AlgHom.commutes]

/-- The immersion of a cell in an affine coefficient chart is a
morphism of algebras over the geometric field. -/
def presentedCoordinateMap : B →ₐ[K] (R) :=
  { (Spec.preimage (u)).hom with
    commutes' := presentedCoordinates_scalar S P Q f a v inside points }

theorem presentedCoordinateMap_spec :
    Spec.map (CommRingCat.ofHom (presentedCoordinateMap S P Q f a v inside points).toRingHom) = (u) :=
  Spec.map_preimage _

/-- The two input polynomial classes become individual linear
coordinates of the bounded presentation, independently of their degrees. -/
theorem presentedCoordinateMap_phase (i : Fin 2) :
    presentedCoordinateMap S P Q f a v inside points (f (Ideal.Quotient.mk _ (![P,Q] i))) =
      equationCoordinate (F) ((i.natAdd n).castSucc) := by
  change (Spec.preimage (u)).hom (f _) = _
  rw [presentedCoordinates_base]
  have eq : projectionPull S P Q (Ideal.Quotient.mk _ (![P,Q] i)) = _ := coordinateRingEquiv_phase S P Q i
  rw [eq,reducedPatternMap_mk,rename_X]

end DimensionGrowth.BettiPhaseGraph
