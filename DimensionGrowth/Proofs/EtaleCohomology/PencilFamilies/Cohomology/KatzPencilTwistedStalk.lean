/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilResidualCompact
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTensorPointAction
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius

/-! The residual linearly twisted coefficient on the original arithmetic
parameter line, and the actual site-point action on its geometric generic stalk. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleSpecialization AffineEtaleStalk EtaleLinearHom
open DimensionGrowth.Fourier EllipticArtinSchreier ArtinSchreierInfinity KloostermanPolynomialCover
attribute [local instance] Sheaf.monoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ)
  (S : Type) [Field S] [CharP S 2]
local instance : Algebra ℤ_[2] S :=
  ((ZMod.castHom (by decide : 2 ∣ 2) S).comp (PadicInt.toZMod (p := 2))).toAlgebra
local notation "Y" => Spec (CommRingCat.of (Polynomial k))
local notation "T" m:arg => (directImageTower 2 P.projection i).obj (op m)
local notation "D" m:arg => (Sheaf.composeAndSheafify (Y).smallEtaleTopology
  (ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ_[2] S))).obj (T m)
local notation "X" => (Polynomial.X : Polynomial k)
local notation "et" => (ArtinSchreierTwist.finiteEtale_fibre k (Polynomial k) (X)).1

/-- The actual higher direct image at the given binary precision, extended to the residual coefficient
field and tensored with the linear Artin–Schreier sheaf on the same line. -/
@[expose] def residualTwistedSheaf (ψ : AddChar k S) (level : ℕ := 0) : ModSheaf (Y) S :=
  (D level) ⊗ ArtinSchreierTwist.characterSheaf (X) (et) ψ

variable (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [NeZero (2 : GenericPoint K)]
local notation "L" => RatFunc K
local notation "E" => GenericPoint K
local notation "param" => Polynomial.eval₂RingHom (algebraMap k (L)) RatFunc.X
local notation "Φ" => geometricPoint (Ω := E) (param)

/-- Some automorphism from positive inertia at infinity acts by a nontrivial
scalar on the geometric generic stalk of the actual twisted sheaf. -/
theorem hasTrivialFiniteWildAction.residualTwistedStalk [Finite S] (h : P.hasTrivialFiniteWildAction p)
    (ψ : AddChar k S) (nt : ψ ≠ 1) (O : ValuationSubring (E))
    (above : O.comap (algebraMap (L) (E)) = (infinity K).valuationSubring) (level : ℕ := 0) :
    ∃ (t : ℝ) (g : Gal((E)/(L))) (c : S), 0 < t ∧ g ∈ upperAt (L) O t ∧ c ≠ 1 ∧
      ∀ v, (pointMap (param) g).sheafFiber.app (P.residualTwistedSheaf i S ψ level) v = c • v := by
  let φ := (algebraMap (L) (E)).comp (param)
  obtain ⟨z,hz⟩ := ArtinSchreierTwist.exists_root k (E) (φ (X))
  let x : ArtinSchreierTwist.Fibre k (φ (X)) := ⟨z,hz⟩
  have eqn : z^Fintype.card k-z = algebraMap (L) (E) (value (Polynomial.X : Polynomial K)) := by
    simpa only [φ,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,value,RatFunc.algebraMap_X] using hz
  let χ := ArtinSchreierTwist.character (F := L) ψ (r := (param) (X)) x.property
  have sw : coefficientSwan O (characterLine χ) ≠ 0 := by
    have sw := polynomialCharacterSwan_eq_degree (p := p) ψ nt (Polynomial.X : Polynomial K)
      (by simp) (by simp) eqn O above
    have one : coefficientSwan O (characterLine χ) = 1 := by
      have atX : (param) (X) = value (Polynomial.X : Polynomial K) := by
        simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,value,RatFunc.algebraMap_X]
      have align (a b : L) (e : a = b) (ha : z^Fintype.card k-z = algebraMap (L) (E) a)
          (hb : z^Fintype.card k-z = algebraMap (L) (E) b) :
          ArtinSchreierTwist.character ψ ha = ArtinSchreierTwist.character ψ hb := by subst b; rfl
      rw [show χ = ArtinSchreierTwist.character ψ eqn from align _ _ atX x.property eqn]
      simpa only [Polynomial.natDegree_X,Nat.cast_one] using sw
    exact one.trans_ne one_ne_zero
  obtain ⟨t,g,pos,mem,non⟩ := exists_wildCharacter_of_swan_ne_zero O χ sw
  refine ⟨t,g,χ g,pos,mem,fun e ↦ non (Units.ext e),?_⟩
  apply sheafTensor_pointMap_smul (F := D level) (G := ArtinSchreierTwist.characterSheaf (X) (et) ψ)
  · apply ModuleCat.hom_ext
    ext v
    apply (tensorStalk ℤ_[2] S (T level) (Φ)).injective
    rw [tensorStalk_pointMap]
    have : CharP (L) p := charP_of_injective_algebraMap (algebraMap k (L)).injective p
    have trivial := h (L) (E) (param) _ (upperAt_proP (infinity K) infinity_surjective O above pos) i level ⟨g,mem⟩
    change (stalkAction (Ω := E) (param) (T level) g).baseChange S _ = _
    rw [trivial,LinearMap.baseChange_one]
    rfl
  · exact ArtinSchreierTwist.characterSheaf_galois_smul (X) (et) ψ (param) (fun a ↦ by
      simp) x g

end DimensionGrowth.Katz.ProjectivePencil
