/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlanePhaseRestriction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneNonzeroBoundary
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineZeroBoundary
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftCoordinates

/-! Boundary vanishing on the full affine frequency line in the reciprocal
chart of one Fourier coordinate over a normal integral parameter algebra. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
-- The reciprocal variable embeds as a coefficient of the frequency polynomial.
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (T : Type) [CommRing T] [IsDomain T]
local notation "Base" F:arg => Polynomial F
local notation "ξ" F:arg => (Polynomial.X : Polynomial F)
local notation "R" F:arg => Polynomial (Polynomial F)
local notation "y" F:arg => (Polynomial.X : Polynomial (Polynomial F))
local notation "r" F:arg => algebraMap (Base F) (R F) (ξ F)
local notation "U" F:arg => Localization.Away (ξ F)
local notation "W" F:arg => Localization.Away (r F)
local notation "S₀" d:arg => Localization.Away d
local notation "V" F:arg d:arg => Localization.Away (algebraMap (Base F) (S₀ d) (ξ F))
local notation "Cov" E:arg F:arg => AdjoinRoot (infinityFinitePolynomial (Fintype.card E) (ξ F) (-1 : (Polynomial F)ˣ))
local notation "c" E:arg F:arg => algebraMap (Base F) (Cov E F) (ξ F)
local notation "Vup" E:arg F:arg d:arg => Localization.Away (algebraMap (Cov E F) (S₀ d) (c E F))
local notation "uu" F:arg => IsLocalization.Away.map (U F) (W F) (algebraMap (Base F) (R F)) (ξ F)
local notation "α" F:arg => (uu F) (IsLocalization.Away.invSelf (S := U F) (ξ F)) *
  algebraMap (R F) (W F) (y F)
local notation "β" F:arg d:arg => (IsLocalization.Away.map (U F) (V F d) (algebraMap (Base F) (S₀ d)) (ξ F))
  (IsLocalization.Away.invSelf (S := U F) (ξ F)) * algebraMap (S₀ d) (V F d) (algebraMap (R F) (S₀ d) (y F))

/-- On the whole frequency line the puncture in the reciprocal input variable is integral. -/
theorem frequencyPlane_domain : IsDomain (W T) := by
  apply Localization.Away.isDomain
  exact Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
attribute [local instance] frequencyPlane_domain

local instance (A : Type) [CommRing A] [IsDomain A] : ConnectedSpace (Spec (.of A)) := inferInstance

variable {T} [IsIntegrallyClosed T] [Algebra k T]
variable (p e : ℕ) [Fact p.Prime] [CharP k p] (size : Fintype.card k = p^e)
  (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
  (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (U T))))) (l : ℤ) (lo : K.IsGE l)
  (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : k)) (van : (N : Λ) = 0)
  (z : GeometricPoint (Spec (.of (R T)))) (zero : (Spec.preimage z.hom).hom (r T) = 0)
  (n : ℤ) (site : BigEtaleSite.{0})
  (sa : schemeSizeBelow site.cutoff (Spec (.of (W T))))
  (sn : schemeSizeBelow site.cutoff (Spec (.of (V T (y T)))))
  (sz : schemeSizeBelow site.cutoff (Spec (.of (V T ((y T)+1)))))
  (su : schemeSizeBelow site.cutoff (Spec (.of (Vup k T ((Polynomial.X : Polynomial (Cov k T))+1)))))
  (sv : schemeSizeBelow site.cutoff (Spec (.of (Vup k T (Polynomial.X : Polynomial (Cov k T))))))
  (za : GeometricPoint (Spec (.of (W T))))
local notation "pb" => etaleModuleDerivedInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom (uu T)))
local notation "pf" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (Spec.algebraMap (R T) (W T))
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "t" => etaleDerivedTensor.{0,0} Λ (Spec (.of (W T)))
local notation "s" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W T)))) 0
local notation "H" => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (R T)))) n

include size order sum lo pos unit van zero sn sz su sv in
/-- For every finite-field frequency and every geometric point over the normal integral parameter scheme,
the actual original phase tensor has no ordinary boundary cohomology at
infinity on the relative reciprocal chart. -/
theorem frequencyPlane_boundary (o : (finiteEtaleFiberFunctor za).obj (cover k (W T) (α T))) :
    IsZero ((pt).obj ((H).obj ((pf).obj (((t).obj ((s).obj
      (artinSchreierLevelSheaf k (W T) (α T) Λ ψ site sa za o))).obj ((pb).obj K))))) := by
  have : CharP (Polynomial T) p := charP_of_injective_algebraMap (algebraMap k (Polynomial T)).injective p
  have uN : IsUnit (N : Polynomial T) := by simpa only [map_natCast] using unit.map (algebraMap k (Polynomial T))
  have coord (d : R T) (hd : IsUnit ((Spec.preimage z.hom).hom d)) :
      (Spec.preimage (frequencyOpen_point d z hd).hom).hom (algebraMap (Base T) (S₀ d) (ξ T)) = 0 :=
    frequencyOpen_point_coordinate (r T) d z hd zero
  have conn (D : Type) [CommRing D] [IsDomain D] : ConnectedSpace (Spec (.of D)) := inferInstance
  have hasPoint (D : Type) [CommRing D] [IsDomain D] : Nonempty (GeometricPoint (Spec (.of D))) :=
    ⟨GeometricPoint.ofPoint _ (⟨⊥,inferInstance⟩ : PrimeSpectrum D)⟩
  by_cases h : (Spec.preimage z.hom).hom (y T) = 0
  · let d := (y T)+1
    have hd : IsUnit ((Spec.preimage z.hom).hom d) := by simp [d,h]
    have : IsDomain (V T d) := frequencyShift_linePunctureDomain T
    have := conn (V T d)
    let zb := (hasPoint (V T d)).some
    obtain ⟨b⟩ := nonempty_finiteEtaleFiber_cover k (β T d) zb
    have comp := frequencyOpen_phaseStalkIso (ξ T) d Λ ψ site sa sz za zb K z hd n o b
    have hz := frequencyShift_lineBoundary (T := T) k p e size Λ ψ order sum K l lo N pos uN van
      (frequencyOpen_point d z hd) (coord d hd) n site sz su sv zb b
    exact hz.of_iso comp
  · let d := (y T)
    have hd : IsUnit ((Spec.preimage z.hom).hom d) := isUnit_iff_ne_zero.mpr h
    obtain ⟨dom,integral,normal⟩ := frequencyShift_chartPunctureNormal (Polynomial.X_ne_zero : ξ T ≠ 0)
      (Polynomial.X_ne_zero : y T ≠ 0)
    have := conn (V T d)
    let zb := (hasPoint (V T d)).some
    obtain ⟨b⟩ := nonempty_finiteEtaleFiber_cover k (β T d) zb
    have comp := frequencyOpen_phaseStalkIso (ξ T) d Λ ψ site sa sn za zb K z hd n o b
    have hz := frequencyOpen_nonzeroBoundary (ξ T) k p e size (size ▸ Fintype.one_lt_card) Λ K N pos uN van l lo
      (frequencyOpen_point d z hd) (coord d hd) n ψ order sum site sn zb b
    exact hz.of_iso comp

end DimensionGrowth.Fourier
