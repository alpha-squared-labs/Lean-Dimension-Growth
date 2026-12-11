/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularProductFibre
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicFibreTop
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularLevelDimension
import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusRelativeRows
import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseImageScalarExtension

/-! The entire degree-four compact group of the residual product in
`Claim.cubicRatio` vanishes. All geometric fibres, including the generic and singular
points of a nonreduced quadratic level, enter compact Leray. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Algebra.TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier
  DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k K B : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
  [CommRing B] [Algebra K B] (U κ : K) (u : U ≠ 0) (nz : κ ≠ 0) (b : B)
local notation "S" => ratioTorusSource U true
local notation "P" => (S) ⊗[K] B
local notation "X₀" => Spec (.of (P))
local notation "Y" => Spec (.of B)
local notation "f" => Spec.map (CommRingCat.ofHom (includeRight (R:=K) (A:=(S)) (B:=B)).toRingHom)
local notation "g" => Spec.algebraMap K B
local notation "z" => ((lambda U true:S) ⊗ₜ[K] b) - ((algebraMap K (S) κ * rho U true) ⊗ₜ[K] (1:B))
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (hk : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ)
local notation "L" => characterOrderLevel ι ψ (n+1)
local notation "χ" => orderTraceCharacterLevel ι ψ k (n+1)
local notation "M" => ArtinSchreierTwist.characterSheaf (z) (Stacks.ArtinSchreier.etale_ring k (z)) (χ)
local notation "E" y:arg => AlgebraicClosure ((Y).residueField y)

include hk nt u nz in
/-- This specializes to the actual scheme-theoretic binary level by
taking B = K[x₀,x₁]/(Q+s) with its original multiplicities. -/
theorem singularConic_residualCompactFour [Algebra k (P)]
    (ground : ∀ x : k, algebraMap k (P) x = algebraMap K (P) (algebraMap k K x))
    [NeZero (2:K)] (dim : topologicalKrullDim (Y) ≤ 1)
    (A : TauCeti.Compactification (f)) (D : TauCeti.Compactification (g))
    (C : TauCeti.Compactification ((f) ≫ (g))) :
    IsZero ((fourierCompactModuleFunctor C.j (L) 4).obj (M)) := by
  let T := (Functor.const ℕᵒᵖ).obj (M)
  have zero : (((2^(n+1)):ℕ):(L)) = 0 := by
    let red := characterOrderLevelScalar ι ψ (n+1)
    simpa only [map_natCast,map_zero] using congrArg red (ZMod.natCast_self (2^(n+1)))
  have ann (a : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj a) = 0 :=
    ⟨2^(n+1),by positivity,coefficientAnnihilator_of_ring _ zero⟩
  apply Katz.compactLeray_diagonal (f) (g) A D C T ann 4 (op 0)
  intro q _
  by_cases high : 2 ≤ q
  · apply (fourierCompactModuleFunctor D.j (L) (4-q)).map_isZero
    let Φ (y : Y) := (Scheme.pointSmallEtale (closurePoint (Y) y)).sheafFiber (A:=ModuleCat.{0} (L))
    have add (y : Y) : (Φ y).Additive := (Φ y).additive_of_preserves_binary_products
    have pts := Scheme.isConservative_pointSmallEtale (fun y : Y ↦ closurePoint (Y) y) (by
      ext y
      simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
      exact ⟨y,default,by simp [closurePoint,Scheme.SpecToEquivOfField]⟩)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (pts.jointlyReflectIsomorphisms (ModuleCat.{0} (L))).jointlyFaithful.map_injective
    rintro ⟨_,⟨y⟩⟩
    change (Φ y).map (𝟙 _) = (Φ y).map 0
    rw [(Φ y).map_id,(Φ y).map_zero]
    let φ := (Spec.preimage (closurePoint (Y) y)).hom
    let : Algebra B (E y) := φ.toAlgebra
    let : Algebra K (E y) := (φ.comp (algebraMap K B)).toAlgebra
    let : IsScalarTower K B (E y) := IsScalarTower.of_algebraMap_eq' (R:=K) («S»:=B) (A:=(E y)) rfl
    let U' := algebraMap K (E y) U
    let κ' := algebraMap K (E y) κ
    let W := ratioTorusSource U' true
    let R := LaurentPolynomial (E y)
    let φ₀ := (algebraMap K (E y)).comp (algebraMap k K)
    let : Algebra k R := ((algebraMap (E y) R).comp φ₀).toAlgebra
    have un : U' ≠ 0 := (map_ne_zero (algebraMap K (E y))).mpr u
    have kn : κ' ≠ 0 := (map_ne_zero (algebraMap K (E y))).mpr nz
    have odd : (2:E y) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap K (E y))).mpr (NeZero.ne (2:K))
    let : NeZero (2:E y) := ⟨odd⟩
    let : IsDomain W := ratioTorusSource_domain U' un odd true
    obtain ⟨h,sq,hc,res⟩ := singularConic_productFibre («E»:=E y) (B:=B) U
    let v := Spec.map (CommRingCat.ofHom h)
    let J := compactification U' un true
    have pbs : IsPullback v (Spec.algebraMap (E y) W) (f) (closurePoint (Y) y) := by
      rwa [←Spec.map_preimage (closurePoint (Y) y)]
    let comp := (RegularTernaryCentre.compactHigherStalk_onFibre pbs A J T ann (op 0) q).some
    have vanish : IsZero ((fourierCompactModuleFunctor J.j (L) q).obj ((arithmeticPullback v (ModuleCat.{0} (L))).obj (M))) := by
      rcases eq_or_lt_of_le high with eq | above
      · subst q
        have base (x : k) : h (algebraMap k (P) x) = algebraMap k W x := by
          rw [ground,hc,IsScalarTower.algebraMap_apply (E y) R W]
          rfl
        exact singularConic_fibreCharacterCompactTwo U' κ' un odd kn ι ψ hk nt n h base (z) (φ b) (res b κ)
      · apply ModuleCat.isZero_iff_subsingleton.mpr
        apply fourierCompactCohomology_above_dimension J.j J.p _ (coefficientAnnihilator_of_ring _ zero) (e:=1) _ (by omega)
        exact J.j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq (compactification_dimension U' un true)
    exact (ModuleCat.isZero_iff_subsingleton.mpr (@Function.Injective.subsingleton _ _ _ comp.injective
      (ModuleCat.subsingleton_of_isZero vanish))).eq_of_src _ _
  · apply ModuleCat.isZero_iff_subsingleton.mpr
    exact fourierCompactCohomology_above_dimension D.j D.p _ (coefficientAnnihilator_of_ring _ zero) dim (by omega)

end DimensionGrowth.CubicRatio
