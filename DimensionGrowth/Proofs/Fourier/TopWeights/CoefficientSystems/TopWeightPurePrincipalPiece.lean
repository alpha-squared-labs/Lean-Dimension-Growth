/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightAllAffineTateClass
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalRankLocus
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightComponentStrata
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndCurveStratum

/-! The End moment of a pure rational lisse representation on a smooth
geometrically connected affine stratum in every dimension. On a principal
chart, matching its full spectrum to the selected roots over the residue
fields also identifies the geometric weight rank at every parameter. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

section Affine

variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
  (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ) (S : Set (Vec (Alg k) p))
  (F : ℕ → TopWeightExtension k) {K : Type} [Field K] [Fintype K]
  [∀ m, Algebra K (F m).carrier] [∀ m, Module.Finite K (F m).carrier]
  (degree : ∀ m, 0 < m → Module.finrank K (F m).carrier = m)
  (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
  (f : X.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (d : ℕ) [SmoothOfRelativeDimension d f]
  (R : Type) [CommRing R] [Algebra K R]
  (iso : X.obj ≅ Spec (.of R)) (overBase : iso.hom ≫ Spec.algebraMap K R = f)
  [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K R) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
  (J : CompactificationOf (Over.mk f)) (b q : ℕ) [Fact b.Prime] [CharP K b] (hcard : Fintype.card K = b^q)
  (hℓ : 2 ≠ b) (ι : ℚ_[2] →+* ℂ) (x : GeometricPoint X.obj) {r : ℕ} (rank : 0 < r)
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[2]) (cont : Continuous ρ)
local notation "E" m:arg => (F (m)).carrier
local notation "Z" y:arg => ((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).roots
include degree J hcard hℓ rank cont iso overBase in
/-- The scalar compact class produces the top Tate eigenvalue of End ρ.
Only the powers of the selected stalk roots are required as spectral input. -/
theorem topWeightEndomorphismData_of_pureAffineStratum
    (parameters : ∀ m, 0 < m → ↥((F m).points S) ≃ fieldValuedPoints f (E m))
    (spectrum : ∀ m (hm : 0 < m) (v : (F m).points S),
      let y := topWeightClosedPointOfFieldPoint f (E m) (parameters m hm v)
      (H.eigenvalues A ψ (F m).embedding v.val i).filter
        (fun z ↦ ‖z‖ = (residueSize (E m))^((i:ℝ)/2)) =
        (Z y).map (· ^ (m / residueDegree f y.val))) :
    Nonempty (TopWeightEndomorphismData H A ψ i d S) := by
  have : Nonempty X.obj := ConnectedSpace.toNonempty
  have scalar := affineParameter_scalarTateEigenvalue R B X f d iso overBase J b q hcard hℓ x ι
  exact topWeightEndomorphismData_of_pureStratum H A ψ i S F degree B X f J b q hcard hℓ ι x ρ cont d
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d f).le
    (representationEnd_tateEigenvalue_of_scalar B X f J b q hcard x ρ cont rank _ _ scalar)
    parameters spectrum

end Affine

namespace Deligne
open EllipticArtinSchreier
variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι
variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] {p n b : ℕ} (I : Ideal (Poly K p)) (g : Poly K p)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g (a)).val
local notation "closedAt" fieldArg:arg a:arg => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=(fieldArg)) (a)

variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]

variable (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))] [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
    (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))) {s : ℕ}
    (ρ : EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →* GL (Fin s) ℚ_[2]) (ct : Continuous ρ) (e : ℚ_[2] →+* ℂ)
local notation "roots" y:arg => closedRepresentationRoots (K:=K) (Y:=(X)) (f) x ρ e (y)

include odd desc size nt ct in
/-- A rational representation with the selected residue-field roots gives
the entire `Claim.detectTopWeight` piece. Its rank may vanish, and the chart need not have a
rational point. -/
theorem arithmeticSeed_purePrincipalPiece
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          roots (closedAt L a)) :
    TopWeightPiece (H) A ψ i d (S) := by
  classical
  have same (y : closedPoints (X)) : (roots y).card = s := by
    simp only [closedRepresentationRoots,IsAlgClosed.card_roots_eq_natDegree,Polynomial.natDegree_map,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have ranks := arithmeticSeed_principalWeightRank raw ι I g A ψ odd desc size nt i
    (fun y ↦ roots y) residue s same
  by_cases zero : s = 0
  · exact Or.inl (fun z hz ↦ (ranks z hz).trans zero)
  refine Or.inr ⟨fun z hz ↦ (ranks z hz).trans_ne zero,?_⟩
  obtain ⟨F,alg,tower,compat,degree⟩ := topWeightExtensions_overDefinitionField k K
  let B := BigEtaleSite.containing (X)
  let U := B.obj (X) (BigEtaleSite.contains_containing _)
  have : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (f)
  let J : CompactificationOf (Over.mk (f)) := Classical.choice IsCofiltered.nonempty
  let prime := ringChar K
  have : CharP K prime := ringChar.charP K
  have : Fact prime.Prime := ⟨CharP.char_is_prime K prime⟩
  obtain ⟨q,_,card⟩ := FiniteField.card K prime
  have hp : 2 ≠ prime := by
    have eq := Algebra.ringChar_eq k K
    exact fun h ↦ odd (eq.trans h.symm)
  apply topWeightEndomorphismData_of_pureAffineStratum (H) A ψ i (S) F degree B U (f) d (R) (Iso.refl _) (Category.id_comp _) J prime q card hp e x (Nat.pos_of_ne_zero zero) ρ ct
    (fun m _ ↦ principalParameterFieldPoints I g (F m) (compat m))
  intro m hm v
  let y := topWeightClosedPointOfFieldPoint (f) (F m).carrier (principalParameterFieldPoints I g (F m) (compat m) v)
  change ((σ).eigenvalues A ψ (F m).embedding v.val i).filter (fun u ↦ ‖u‖ = (residueSize (F m).carrier)^((i:ℝ)/2)) =
    (roots y).map (· ^ (m / residueDegree (f) y.val))
  simpa only [degree m hm] using arithmeticSeed_principalClosedPoint_topPowers raw ι I g A ψ odd desc size nt i
    (fun y ↦ roots y) residue (F m) (compat m) v

end Deligne
end DimensionGrowth
