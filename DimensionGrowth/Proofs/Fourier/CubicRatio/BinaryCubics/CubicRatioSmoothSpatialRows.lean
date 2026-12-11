/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSmoothFrequencyFibre
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothLeadingBaseChange

/-! Above the spatial middle degree, the universal smooth cubic row
vanishes at every positive precision of the selected character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
  Stacks.ConstantSheaf Stacks.ArtinSchreier Stacks.Frobenius
namespace DimensionGrowth.CubicRatio
open DimensionGrowth.Fourier WeilDeformation PhasePair EllipticArtinSchreier BettiPhaseGraph
  ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem lisseZero_of_point {S : Scheme.{0}} [ConnectedSpace S] (Λ : Type) [CommRing Λ] [Finite Λ]
    (V : EtaleModules.{0,0} Λ S) (loc : IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology V)
    (z : GeometricPoint S) (zero : IsZero (geometricSections Λ z V)) : IsZero V := by
  let pt (y : S) := geometricPointAt S y
  let _ : PreservesColimits (forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} Λ
  let _ : PreservesFilteredColimits (forget (ModuleCat.{1} Λ)) :=
    comp_preservesFilteredColimits (forget₂ (ModuleCat.{1} Λ) AddCommGrpCat) (forget AddCommGrpCat)
  have pts := Scheme.isConservative_pointSmallEtale_ulift.{0,0} (fun y : S ↦ (pt y).hom) (by
    ext y
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨y,default,geometricPointAt_liesOver _ _⟩)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (pts.jointlyReflectIsomorphisms (ModuleCat.{1} Λ)).jointlyFaithful.map_injective
  rintro ⟨_,⟨y⟩⟩
  let Φ := (Scheme.pointSmallEtale (pt y).hom).ulift.{1}.sheafFiber (A:=ModuleCat.{1} Λ)
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  change Φ.map (𝟙 V) = Φ.map 0
  rw [Φ.map_id,Φ.map_zero]
  exact (zero.of_iso ((lisseGeometricSectionsIso Λ z (pt y) V loc) ≪≫
    (etaleModuleInverseImageGlobalSectionsIsoSheafFiber.{0,0} Λ (pt y).residueField (pt y).hom).app V).symm).eq_of_src _ _

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  (n : ℕ) (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj
    (cover k (Polynomial k) Polynomial.X))
local notation "K" => Alg k
local notation "Λ" => characterOrderLevel ι ψ (n+1)
local notation "χ" => originalOrderCharacter ι ψ n
local notation "O" => parameterOpen k m 2
local notation "R" => CoeffRing k (m+1) 3
local notation "T" => Poly (R) (m+1)
local notation "x₀" => geometricPointAt (Spec (.of (T))) (Classical.arbitrary _)
local notation "J₀" => affineCompactification (R) (m+1)
local notation "V" q:arg => openCompactImage k m 2 (Λ) (χ) B (x₀) (J₀) q

include o in
/-- The whole smooth cubic parameter open has zero compact row above
the middle at each positive precision, even at nonclosed parameters. -/
theorem smoothCubic_universalUpperZero (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k))
    (nt : ψ ≠ 1) (q : ℕ) (high : m+1 < q) : IsZero (V q) := by
  have nz : (3:k) ≠ 0 := by
    intro h
    have dvd : ringChar k ∣ 3 := (ringChar.spec k 3).mp (by simpa only [Nat.cast_ofNat] using h)
    have eq := tame.symm.eq_one_of_dvd dvd
    exact (CharP.char_is_prime k (ringChar k)).ne_one eq
  let : IrreducibleSpace (O).toScheme := parameterOpen_irreducible k m 2 nz
  let : ConnectedSpace (O).toScheme := IrreducibleSpace.connectedSpace _
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let P := fermatForm (K) (m+1) 2
  have hom := fermatForm_homogeneous (K) (m+1) 2
  have sm := fermatForm_smooth (K) (m+1) 2 (by simpa only [map_natCast] using
    ((map_ne_zero (algebraMap k (K))).mpr (show ((2+1:ℕ):k) ≠ 0 from nz)))
  let J := affineCompactification (K) (m+1)
  have : Countable (K) := Set.countable_univ_iff.mp
    ((Algebraic.countable k (K)).mono (fun t _ ↦ Algebra.IsAlgebraic.isAlgebraic t))
  let c := Katz.finiteCharacterResidue ι ψ
  obtain ⟨w,van⟩ := exists_frequency_compactZero (m+1) (Λ) (χ) B o (originalOrder_cardUnit c odd n)
    (originalOrderCharacter_sum c odd nt n) P J q high
  let F := P + linForm w
  have lin : (linForm w).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  have deg : F.totalDegree ≤ 3 := (totalDegree_add _ _).trans (max_le hom.totalDegree_le (lin.totalDegree_le.trans (by decide)))
  have lead : homogeneousComponent 3 F = C ((1:(K)ˣ):K) * map (algebraMap (K) (K)) P := by
    change homogeneousComponent 3 (P+linForm w) = _
    rw [map_add,homogeneousComponent_eq_self hom,homogeneousComponent_eq_zero _ _ (lin.totalDegree_le.trans_lt (by decide : 1 < 3))]
    simp [P,MvPolynomial.map_id]
  have good := familyCoefficients_mapsTo_smooth k (m:=m) (d:=2) F deg P hom sm 1 lead
  let g := affineSmoothParameter k m 2 F good
  let z : GeometricPoint (O).toScheme := ⟨K,g⟩
  have e := affineSmoothOrderRowIso k m 2 F deg ι ψ n B o J good q
  apply lisseZero_of_point (Λ) (V q) (smoothLeadingOrderRows k m 2 ι ψ n B (x₀) (J₀) odd tame q) z
  exact (etaleModuleGlobalSections.{0,0} (Λ) (Spec (.of (K)))).map_isZero (van.of_iso e)

/-- On an arbitrary affine family with smooth cubic leading form the actual
relative compact rows above the spatial dimension vanish. -/
theorem smoothCubic_affineUpperZero (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k))
    (nt : ψ ≠ 1) {A : Type} [CommRing A] [Algebra k A] (F : Poly A (m+1)) (deg : F.totalDegree ≤ 3)
    (good : Set.range (Spec.map (CommRingCat.ofHom (familyCoefficients k 3 F).toRingHom)).base ⊆ (O).carrier)
    (J : CompactificationOf (Over.mk (Spec.algebraMap A (Poly A (m+1))))) (q : ℕ) (high : m+1 < q) :
    IsZero (relativeCompactCohomology (Λ) (Spec.algebraMap A (Poly A (m+1))) J
      (affineFourierPhase k (Λ) (χ) B o F) q) := by
  let g := affineSmoothParameter k m 2 F good
  have z := smoothCubic_universalUpperZero k m ι ψ n B o odd tame nt q high
  exact ((etaleModuleInverseImage.{0,0} (Λ) g).map_isZero z).of_iso
    (affineSmoothOrderRowIso k m 2 F deg ι ψ n B o J good q).symm

end DimensionGrowth.CubicRatio
