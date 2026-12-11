/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverEtale
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverIntegrand
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverNormal
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRootPhaseBoundary

/-! The zero-frequency boundary on the Fourier line over a normal integral
parameter algebra, in the ringed-site derived tensor presentation. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
-- In k[ξ][y] the input polynomial ring embeds by the coefficient map.
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
local notation "line" F:arg => Polynomial F
local notation "par" F:arg => (Polynomial.X : Polynomial F)
local notation "Cov" E:arg F:arg => AdjoinRoot (infinityFinitePolynomial (Fintype.card E) (par F) (-1 : (Polynomial F)ˣ))
local notation "c" E:arg F:arg => algebraMap (line F) (Cov E F) (par F)
local notation "Freq" R:arg => Localization.Away (Polynomial.X+1 : Polynomial R)
local notation "W" R:arg t:arg => Localization.Away (algebraMap R (Freq R) t)
local notation "U" t:arg => Localization.Away t
local notation "phase" R:arg t:arg => frequencyShiftInputMap t (IsLocalization.Away.invSelf (S := (U t)) t) *
  algebraMap (Freq R) (W R t) (algebraMap (Polynomial R) (Freq R) Polynomial.X)
local notation "W₀" F:arg => W (line F) (par F)
local notation "W₁" E:arg F:arg => W (Cov E F) (c E F)
local notation "W₂" E:arg F:arg => Localization.Away (algebraMap (Cov E F) (InfinityFrequencyRing (Cov E F)) (c E F))
local notation "j" F:arg => Spec.algebraMap (Freq (line F)) (W₀ F)
local notation "i" E:arg F:arg => Spec.algebraMap (Freq (Cov E F)) (W₁ E F)
local notation "h" F:arg => Spec.map (CommRingCat.ofHom (frequencyShiftInputMap (par F)))
local notation "u" E:arg F:arg => Spec.map (CommRingCat.ofHom (IsLocalization.Away.map (U (par F)) (U (c E F))
  (algebraMap (line F) (Cov E F)) (par F)))

private theorem shiftPolynomial_ne (R : Type) [CommRing R] [Nontrivial R] : (Polynomial.X+1 : Polynomial R) ≠ 0 := by
  intro eq
  have val := congrArg (Polynomial.eval (0:R)) eq
  simp at val

/-- The punctured standard input and shifted frequency chart is an integral domain. -/
theorem frequencyShift_linePunctureDomain : IsDomain (W₀ T) :=
  (frequencyShift_chartPunctureNormal (Polynomial.X_ne_zero : (par T) ≠ 0) (shiftPolynomial_ne (line T))).1
attribute [local instance] frequencyShift_linePunctureDomain

local instance (R : Type) [CommRing R] [IsDomain R] : ConnectedSpace (Spec (.of R)) := inferInstance

variable {T} [Algebra k T]
variable (p e : ℕ) [Fact p.Prime] [CharP k p] (size : Fintype.card k = p^e)
  (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
  (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (U (par T)))))) (l : ℤ) (lo : K.IsGE l)
  (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : Polynomial T)) (van : (N : Λ) = 0)
  (z : GeometricPoint (Spec (.of (Freq (Polynomial T)))))
  (zero : (Spec.preimage z.hom).hom (algebraMap (Polynomial T) (Freq (Polynomial T)) (par T)) = 0)
  (n : ℤ) (site : BigEtaleSite.{0})
  (sa : schemeSizeBelow site.cutoff (Spec (.of (W₀ T)))) (sb : schemeSizeBelow site.cutoff (Spec (.of (W₁ k T))))
  (sc : schemeSizeBelow site.cutoff (Spec (.of (W₂ k T)))) (za : GeometricPoint (Spec (.of (W₀ T))))
local notation "q" => Fintype.card k
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "L₀" o:arg => Stacks.ArtinSchreier.artinSchreierLevelSheaf k (W₀ T) (phase (line T) (par T)) Λ ψ site sa za o
local notation "s" F:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of F))) 0
local notation "M" o:arg => (((etaleDerivedTensor.{0,0} Λ (Spec (.of (W₀ T)))).obj ((s (W₀ T)).obj (L₀ o))).obj
  ((pb (h T)).obj K))
local notation "pt" zz:arg => (Scheme.pointSmallEtale (GeometricPoint.hom zz)).sheafFiber (A := ModuleCat.{1} Λ)
local notation "H" F:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of F))) n

include size order sum lo pos unit van zero sb sc in
/-- On D(y+1), including at y=0, the ordinary derived open image of the
original xy phase has zero boundary cohomology stalk for every bounded-below
input on the punctured line over the parameter algebra T. -/
theorem frequencyShift_lineBoundary (o : (finiteEtaleFiberFunctor za).obj
    (Stacks.ArtinSchreier.cover k (W₀ T) (phase (line T) (par T)))) :
    IsZero ((pt z).obj ((H (Freq (line T))).obj ((pf (j T)).obj (M o)))) := by
  have two : 2 ≤ (q) := Fintype.one_lt_card
  obtain ⟨dom,normal,nz⟩ := frequencyShift_inputLineNormal T (q) two
  have : CharP (Cov k T) p := charP_of_injective_algebraMap (algebraMap k (Cov k T)).injective p
  obtain ⟨dw,iw,nw⟩ := frequencyShift_chartPunctureNormal nz (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (Cov k T)) ≠ 0)
  obtain ⟨dw',iw',nw'⟩ := frequencyShift_chartPunctureNormal nz (shiftPolynomial_ne (Cov k T))
  have : IsDomain (W₁ k T) := dw'
  have : IsIntegral (Spec (.of (W₁ k T))) := iw'
  have : IsDomain (W₂ k T) := dw
  have : IsIntegral (Spec (.of (W₂ k T))) := iw
  have : IsNormal (Spec (.of (W₂ k T))) := nw
  have connected (R : Type) [CommRing R] [IsDomain R] : ConnectedSpace (Spec (.of R)) := inferInstance
  have := connected (W₁ k T)
  have := connected (W₀ T)
  let zb : GeometricPoint (Spec (.of (W₁ k T))) := GeometricPoint.ofPoint (Spec (.of (W₁ k T))) (⟨⊥,inferInstance⟩ : PrimeSpectrum (W₁ k T))
  obtain ⟨b⟩ := Stacks.ArtinSchreier.nonempty_finiteEtaleFiber_cover k (phase (Cov k T) (c k T)) zb
  let coh := frequencyShift_coverIntegrand (par T) Λ ψ site sa sb za zb o b K
  let up := (pb (u k T)).obj K
  have below : up.IsGE l := Functor.isGE_obj_mapDerivedCategory (etaleModuleInverseImage.{0,0} Λ (u k T)) K l lo
  let Z := frequencyShift_coverLift (q) Fintype.card_pos (par T) z zero
  let root := frequencyShift_coverRoot (q) two (par T)
  have uN : IsUnit (N : (Cov k T)) := by simpa only [map_natCast] using unit.map (algebraMap (line T) (Cov k T))
  have hz := frequencyShift_boundary_of_inputRoot (c k T) k p e size (size ▸ two) Λ up N pos uN van l below Z
    (frequencyShift_coverLift_coordinate (q) Fintype.card_pos (par T) z zero) n ψ order sum site sc sb zb root.val root.property b
  let O := (pf (i k T)) ⋙ (H (Freq (Cov k T))) ⋙ (pt Z)
  exact frequencyShift_chartOpenDescent (par T) k Λ order isAddTorsion_of_finite (M o) z zero n
    (hz.of_iso (O.mapIso coh))

end DimensionGrowth.Fourier
