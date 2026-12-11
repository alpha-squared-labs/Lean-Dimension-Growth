/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeCellSpecialization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeOrderSignedComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-! The fixed-prime universal cut gives lissity of the original signed
character order on each actual affine pullback of the integral cell. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
local notation "ar" => p+n+2
local notation "j" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphParameterIndex p n
local notation "T" => integralSignedCellRing s (ar) a (j)
local notation "π" => integralSignedCellProjection s a (j) (idx)
local notation "u" => integralSignedCellCoordinate s (ar) a (j) (j)
local notation "r" => integralSignedCellCoordinate s (ar) a (j) ((0 : Fin 2).natAdd (p+n))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" l:arg => characterOrderLevel ι ψ ((l:ℕ)+1)
local notation "q" l:arg => (orderLevelMap ι ψ ((l:ℕ)+1)).comp (modPow k (l+1))

/-- On each reduced affine parameter chart the given coordinate square
controls the unmodified coefficient order of the original character.
All compactifications and all cohomological degrees are allowed. -/
def integralCellOriginalOrderLisseOn (coeff : IntegralPatternRing (ar) b s →+* K)
    (P : PrimeSpectrum (Poly K p)) (d : Poly K p) : Prop :=
  ∀ (V : Scheme.{0}) [IsReduced V] [CompactSpace V] [QuasiSeparatedSpace V]
    (c : V ⟶ Spec (.of (Poly K p))), (∀ z,P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
    ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
      (t : (T) →+* R) (f : Spec (.of R) ⟶ V) (w : Poly K p →ₐ[K] R), f ≫ c = sp w.toRingHom →
      IsPullback (sp t) f (π) (c ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin p) coeff) :
        CommRingCat.of (Poly (IntegralPatternRing (ar) b s) p) ⟶ CommRingCat.of (Poly K p))) →
      ∀ (J : CompactificationOf (Over.mk f)) (et : Algebra.Etale R (KummerSign.Cover (t (u))))
        (l : ℕ) (i : ℤ), IsFiniteTypeLocallyConstant (Λ l) V.smallEtaleTopology
          (PhasePair.relativeCompactCohomology (Λ l) f J
            (finiteEtaleSignedCoefficient (q l) (t (u)) et (t (r)) (originalOrderCharacter ι ψ l)) i)

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ℓ ≠ 2)] [Algebra (ZMod ℓ) k] [Algebra (ZMod ℓ) K]
local notation "A₀" => primeFieldSignedCellRing s a (j) (idx) ℓ
local notation "γ" => primeFieldSignedCellInclusion s a (j) (idx) ℓ
local notation "β" => primeFieldSignedCellParameterMap s a (j) (idx) ℓ
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod ℓ) ℂ)
local notation "L" l:arg => characterOrderLevel ι (χ) ((l:ℕ)+1)
local notation "Q" l:arg => (orderLevelMap ι (χ) ((l:ℕ)+1)).comp (modPow (ZMod ℓ) (l+1))
attribute [local instance] primeFieldCellScalarAlgebra
local instance primeSourceNontrivial : Nontrivial (A₀) := primeFieldSignedCell_nontrivial s a (j) (idx) ℓ Fact.out

/-- The trace multiplier depends only on the character. Every prime-cell
cut for this multiplier works for the original sheaf on all affine cells. -/
theorem originalOrderLisseOn_of_primeCell (nt : ψ ≠ 1) :
    ∃ v : kˣ, ∀ (θ : IntegralPatternRing (ar) b s →+* K) (P : PrimeSpectrum (Poly K p)) (d : Poly K p),
      primeFieldSignedCell_lisseOn p n s a ℓ ι θ (algebraMap k K (v:k)) P d →
      integralCellOriginalOrderLisseOn s a ι ψ θ P d := by
  obtain ⟨v,cmp⟩ := signedCoefficient_originalPrimeOrder (ℓ := ℓ) ι ψ nt Fact.out
  refine ⟨v,?_⟩
  intro θ P d loc V _ _ _ c on R _ _ _ _ _ t f w coord sq J et l i
  let : Algebra (ZMod ℓ) R := Algebra.compHom R (algebraMap (ZMod ℓ) k)
  let : IsScalarTower (ZMod ℓ) k R := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨h,left,scalar,pb⟩ := primeFieldSignedCell_specialization (ℓ := ℓ) s a θ (algebraMap k K (v:k)) c t f w coord sq
  let et₀ := primeFieldSignedCell_coverEtale p n s a ℓ
  let r₀ := (β) (C Polynomial.X) * (γ) (r)
  let scale := algebraMap k R (v:k) * t (r)
  have hu : h ((γ) (u)) = t (u) := DFunLike.congr_fun left (u)
  have hr : h r₀ = scale := by
    rw [show h r₀ = h ((β) (C Polynomial.X)) * h ((γ) (r)) from h.map_mul ..,scalar,
      ← IsScalarTower.algebraMap_apply k K R,show h ((γ) (r)) = t (r) from DFunLike.congr_fun left (r)]
  let et' : Algebra.Etale R (KummerSign.Cover (h ((γ) (u)))) := hu ▸ et
  let G := finiteEtaleSignedCoefficient (Q l) (t (u)) et scale (originalOrderCharacter ι (χ) l)
  let native := finiteSigned_specializationIso (Q l) (Q l) (γ) h (u) (integralSignedCell_quadraticCover s (ar) a (j)).1
    et₀ et' r₀ (originalOrderCharacter ι (χ) l)
  let e : _ ≅ G := native ≪≫ eqToIso (by
    dsimp only [G]
    congr 1)
  have ffp := integralSignedCellProjection_finitePresentation s a (j) (idx)
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsSeparated f := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have : QuasiCompact f := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  let J' := ((integralProjectedCellCompactification p n s a (idx)).baseChange
    (primeFieldSignedCell_square s a (j) (idx) ℓ)).baseChange pb
  let low := loc V c on _ (sp h.toRingHom) f pb l i
  let homology := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (L l) V) i
  let single := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (L l) (Spec (.of R))) 0
  let functor := single ⋙ derivedLowerShriek.{0,0} f J' (L l) ⋙ homology
  let changeJ := (derivedLowerShriekCompactificationIso f J' J (L l)).app
    ⟨single.obj G,isTorsionPlus_of_finite (L l) _ _⟩
  have gloc := isFiniteTypeLocallyConstant_congr _ _ (functor.mapIso e ≪≫ homology.mapIso changeJ) low
  let F := finiteEtaleSignedCoefficient (q l) (t (u)) et (t (r)) (originalOrderCharacter ι ψ l)
  obtain ⟨e'⟩ := cmp R (t (u)) et (t (r)) l
  let H (D : Type) [CommRing D] := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} D (Spec (.of R))) 0 ⋙
    derivedLowerShriek.{0,0} f J D ⋙ DerivedCategory.Plus.homologyFunctor _ i
  let unitIso (D : Type) [CommRing D] (M : EtaleModules.{0,0} D (Spec (.of R))) :=
    (H D).mapIso ((etaleModuleInverseImageIdIso.{0,0} D (Spec (.of R))).app M)
  apply isFiniteTypeLocallyConstant_congr _ _ (unitIso (Λ l) F)
  exact binaryOrderCompact_lisse_of_iso (characterOrder_eq_primeOrder (p:=ℓ) ι ψ nt) l F G e' (𝟙 _) f J i
    (isFiniteTypeLocallyConstant_congr _ _ (unitIso (L l) G).symm gloc)

end DimensionGrowth.Fourier
