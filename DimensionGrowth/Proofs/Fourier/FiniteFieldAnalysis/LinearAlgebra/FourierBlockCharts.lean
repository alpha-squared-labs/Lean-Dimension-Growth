/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockIntegral

/-! The two coordinate charts used by successive integration. In the
remaining chart the distinguished frequency becomes a parameter. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (R : Type) [CommRing R] [Algebra k R] (m : ℕ)
local notation "V" n:arg S:arg => MvPolynomial (Fin n) S
local notation "W" n:arg S:arg => V n (V n S)
local notation "D" => V m R
/-- The coordinate ring of the input-frequency product. -/
abbrev blockProductRing (S₀ : Type) [CommRing S₀] (n : ℕ) : CommRingCat :=
  .of (MvPolynomial (Fin n) (MvPolynomial (Fin n) S₀))
abbrev blockCoordinatePlane (S₀ : Type) [CommRing S₀] : CommRingCat := .of (Polynomial (Polynomial S₀))
abbrev blockLineProjection (S₀ : Type) [CommRing S₀] : Spec (blockCoordinatePlane S₀) ⟶ Spec (.of (Polynomial S₀)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : Polynomial S₀ →+* Polynomial (Polynomial S₀)))
local notation "E" => W m R
local notation "Param" => Polynomial R
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
/-- Projection of the polynomial product onto its frequency vector. -/
@[expose] def blockProjection (S₀ : Type) [CommRing S₀] (n : ℕ) :
    Spec (.of (W n S₀)) ⟶ Spec (.of (V n S₀)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : V n S₀ →+* W n S₀))
local notation "b" => blockProjection
local notation "q" => blockLineProjection (blockProductRing R m)
/-- Spectrum of the reordering of the remaining coordinates. -/
@[expose] def blockReorderScheme : Spec (.of (W m (Param))) ≅ Spec (.of (Polynomial (E))) :=
  Scheme.Spec.mapIso (blockPlaneEquiv R m).toCommRingCatIso.op
local notation "z" => blockReorderScheme R m
/-- Spectrum of the coordinate splitting of the full product. -/
@[expose] def blockSplitScheme : Spec (blockCoordinatePlane (blockProductRing R m)) ≅ Spec (blockProductRing R (m+1)) :=
  Scheme.Spec.mapIso (@RingEquiv.toCommRingCatIso (blockProductRing R (m+1)) (blockCoordinatePlane (blockProductRing R m)) _ _
    (blockSuccessorEquiv R m)).op
local notation "a" => blockSplitScheme R m
local notation "line" => (blockLineEquiv R m).restrictScalars k
local notation "split" => (MvPolynomial.finSuccEquiv R m).restrictScalars k
local notation "freq" => Scheme.Spec.mapIso (((MvPolynomial.finSuccEquiv R m).trans (blockLineEquiv R m)).toRingEquiv.toCommRingCatIso.op)
local notation "φ" => blockInput k R m
local notation "m₁" => Polynomial.mapAlgHom (φ)
local notation "input" => coordinateInputAlg k (E)

/-- After splitting one input-frequency pair, the full projection integrates
that input and then projects away the other inputs in the reordered chart. -/
theorem blockProjection_splitSquare : IsPullback (a).hom ((q) ≫ ((z).inv ≫ b (Param) m))
    (b R (m+1)) (freq).hom := by
  apply IsPullback.of_horiz_isIso
  constructor
  change Spec.map _ ≫ Spec.map _ = (Spec.map _ ≫ (Spec.map _ ≫ Spec.map _)) ≫ Spec.map _
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (blockSuccessorEquiv_frequency R m)

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "G" R:arg n:arg => blockIntegrand k R n Λ ψ B o
local notation "r" => blockPair R m

/-- In the reordered chart the remaining twist and input give exactly the
smaller vector integrand over R[y₀]. -/
def blockIntegrand_remaining (L : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (Polynomial (D)))))) :
    (P (z).hom).obj ((T (Polynomial.C (r))).obj ((P (sp (m₁))).obj L)) ≅
      (G (Param) m).obj ((P (sp (line).toAlgHom)).obj L) := by
  let u := affineIntegrand_transport k Λ ψ B o (A := Polynomial (D)) (A' := V m (Param)) (C := Polynomial (E)) (C' := W m (Param)) (m₁) (blockPlaneAlgEquiv k R m).toAlgHom
    (line).toAlgHom (blockInput k (Param) m) (blockPlaneEquiv_input R m) (Polynomial.C (r)) (blockPair (Param) m) (blockPlaneEquiv_pair R m) L
  exact u

/-- The full integrand on the split plane has phase x₀y₀ plus the remaining
dot product, and its input is the prescribed pullback from the original vector. -/
def blockIntegrand_split (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (V (m+1) R))))) :
    (P (a).hom).obj ((G R (m+1)).obj K) ≅
      (T (coordinatePair (E) + Polynomial.C (Polynomial.C (r)))).obj
        ((P (sp (input))).obj ((P (sp (m₁))).obj ((P (sp (split).toAlgHom)).obj K))) := by
  let g := (input).comp (m₁)
  let K' := (P (sp (split).toAlgHom)).obj K
  let u := affineIntegrand_transport k Λ ψ B o (blockInput k R (m+1)) (blockSuccessorAlgEquiv k R m).toAlgHom
    (split).toAlgHom g (blockSuccessorEquiv_input R m) _ _ (blockSuccessorEquiv_pair R m) K
  let v := (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp (input)) (sp (m₁))).app K'
  have fac : sp g = (sp (input)) ≫ (sp (m₁)) := by rw [← Spec.map_comp]; rfl
  let h := congrArg (fun f => (P f).obj K') fac
  exact u ≪≫ (T (coordinatePair (E) + Polynomial.C (Polynomial.C (r)))).mapIso (eqToIso h ≪≫ v)

end DimensionGrowth.Fourier
