/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyFractionAction
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderMarkedStalk

/-! The arithmetic representation of the marked integral rows has the
original marked Frobenius spectrum in the character coefficient field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance 2100] IrreducibleSpace.connectedSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000

/-- Conjugate finite-dimensional module endomorphisms have identical characteristic polynomials. -/
theorem charpoly_intertwined {K : Type} [Field K] {M N : ModuleCat.{1} K}
    [Module.Finite K M] [Module.Finite K N] (e : M ≅ N) (v : M ⟶ M) (w : N ⟶ N)
    (eqn : v ≫ e.hom = e.hom ≫ w) : v.hom.charpoly = w.hom.charpoly := by
  have h : e.toLinearEquiv.conj v.hom = w.hom := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact (congrArg (fun q ↦ e.toLinearEquiv (v q)) (e.toLinearEquiv.symm_apply_apply x)).trans
      (ConcreteCategory.congr_hom eqn x)
  rw [← h, LinearEquiv.charpoly_conj]

variable {k S E : Type} [Field k] [Fintype k] [CommRing S] [Algebra k S]
    [Field E] [Fintype E] [Algebra k E] {n : ℕ}
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "inc" => algebraMap (L) Coeff
local notation "X₀" => Spec (.of S)
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
variable [Nontrivial (markedChartRing S ((1 : Fin 2).natAdd n))]
    (T : OpenClosedCut (Spec (.of (Poly S (n+2)))))
    (et : Algebra.Etale (markedChartRing S ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly S (n+2))
      (markedChartRing S ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure S ((1 : Fin 2).natAdd n))))
    [IrreducibleSpace (Spec (.of S))] (hX : IsGeometricallyUnibranch (Spec (.of S)))
    (x : GeometricPoint (Spec (.of S))) (i : ℕ)
local notation "F" => markedOrderCompactRows (v₀) (w₀) T ι ψ et J (i:ℤ)
local instance (V : (X₀).Etale) : HasSheafify ((X₀).smallEtaleTopology.over V) (ModuleCat.{1} (O)) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (X₀).smallEtaleTopology (O) V
local notation "ρ" => arithmeticMonodromyFraction (Q) x (F)
local notation "limχ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (Q)

/-- A finite-dimensional coefficient-field realization of the tower with
an intertwining isomorphism computes the original full root multiset. -/
theorem characterOrderFrobeniusRoots_of_intertwiner {D : ℕᵒᵖ ⥤ ModuleCat.{1} (O)} (d : D ⟶ D)
    {M : ModuleCat.{1} (L)} [Module.Finite (L) M] (w : M ⟶ M) (e : M ≅ (limχ).obj D)
    (comm : w ≫ e.hom = e.hom ≫ (limχ).map d) :
    characterOrderFrobeniusRoots ι ψ d = (w.hom.charpoly.map (ι.comp (inc))).roots := by
  have : Module.Finite (L) ((limχ).obj D) := Module.Finite.equiv e.toLinearEquiv
  rw [characterOrderFrobeniusRoots,dite_eq_left (by assumption : Module.Finite (L) _),
    charpoly_intertwined e w _ comm]

include hX in
/-- Every finite-field parameter has the full original multiset of Frobenius
eigenvalues, with multiplicities, on the marked coefficient-field representation. -/
theorem markedMonodromy_parameterRoots
    (lc : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) (X₀).smallEtaleTopology ((F).obj m))
    [Module.Finite (L) (ρ).V] (a : S →+* E)
    (base : ∀ c, a (algebraMap k S c) = algebraMap k E c) (odd : ringChar k ≠ 2)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
    (t : finiteEtaleFiberFunctor (Stacks.Frobenius.rationalGeometricPoint (Alg E) (Spec.map (CommRingCat.ofHom a))) ≅
      finiteEtaleFiberFunctor x) :
    ((((ρ).ρ (parameterFrobeniusElement x p q card (Spec.map (CommRingCat.ofHom a)) t)).asHom.hom).charpoly.map
      (ι.comp (inc))).roots = relativeMarkedStalkRoots T et J a ι ψ p q card i := by
  let s := Spec.map (CommRingCat.ofHom a)
  let f := Functor.whiskerLeft (F) (geometricFrobeniusStalkFunctor (ModuleCat.{1} (O)) (Alg E) p q card s)
  let σ := parameterFrobeniusElement x p q card s t
  obtain ⟨e,he⟩ := arithmeticMonodromyFraction_parameterFrobenius (Q) hX x (F) lc p q card s t
  rw [← markedOrderCompactRows_frobeniusRoots ι ψ T et J a base odd p q card i]
  exact (characterOrderFrobeniusRoots_of_intertwiner ι ψ f ((ρ).ρ σ).asHom e he).symm
end DimensionGrowth.Deligne
