/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineStrictGermComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterGenericFibre
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

/-! SGA 7 I, Exposé I, 4.2(ii). The strict local parameter ring at the
special generic prime can be computed with any geometric point over that
prime, with its original polynomial coordinates. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {K L : Type} [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
local notation "X" => Spec (CommRingCat.of R)
local instance (s : Spec (.of K) ⟶ (X)) : Algebra R (etaleCartierRingGerm s) :=
  (smallEtaleAffineGerm s).toAlgebra

/-- The comparison of ring stalks takes a chart germ to the germ on the
same chart with the induced geometric lift. -/
theorem pointMap_germ {Z : Scheme.{0}} {Φ Ψ : Z.smallEtaleTopology.Point}
    (f : Φ ⟶ Ψ) (O : Z.Etaleᵒᵖ ⥤ CommRingCat.{0}) (U : Z.Etale) (b : Ψ.fiber.obj U) :
    Ψ.toPresheafFiber U b O ≫ f.presheafFiber.app O = Φ.toPresheafFiber U (f.hom.app U b) O := by
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]

/-- Extending the separably closed values of a point gives an isomorphism
of small étale structure-ring stalks which commutes with the given coordinates. -/
def smallEtaleAffineGermExtension (s : Spec (.of K) ⟶ (X)) (t : Spec (.of L) ⟶ (X))
    (a : Spec (.of L) ⟶ Spec (.of K)) (fac : a ≫ s = t) :
    etaleCartierRingGerm s ≃ₐ[R] etaleCartierRingGerm t := by
  let u : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (X) := ⟨K,s⟩
  let v : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (X) := ⟨L,t⟩
  let m : v ⟶ u := ⟨a,fac⟩
  let f := (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor (X)).map m
  let O := etaleRingSections (X)
  let e := asIso (f.presheafFiber.app O)
  refine AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv fun r ↦ ?_
  let b : (Scheme.pointSmallEtale s).fiber.obj (baseObject (X)) := Over.homMk s (Category.comp_id _)
  let b' : (Scheme.pointSmallEtale t).fiber.obj (baseObject (X)) := Over.homMk t (Category.comp_id _)
  have hb : f.hom.app _ b = b' := Over.OverMorphism.ext fac
  have natural : (Scheme.pointSmallEtale s).toPresheafFiber _ b O ≫ f.presheafFiber.app O =
      (Scheme.pointSmallEtale t).toPresheafFiber _ b' O := by
    rw [← hb]
    exact pointMap_germ f O _ b
  exact ConcreteCategory.congr_hom natural ((Scheme.ΓSpecIso (.of R)).inv r)

variable (p : Ideal R) [p.IsPrime] (x : GeometricPoint (Spec (CommRingCat.of R)))

private def sepClosureEmbedding (k Ω : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] :
    SeparableClosure k →ₐ[k] Ω := IsAlgClosed.lift

/-- A field-valued geometric point centred at p factors through its
canonical separable residue closure. -/
theorem affineResiduePoint_factor (centre : (x.hom default).asIdeal = p) :
    ∃ a : Spec (.of x.residueField) ⟶ Spec (.of (SeparableClosure p.ResidueField)),
      a ≫ affineResidueGeometricPoint p = x.hom := by
  let f := (Spec.preimage x.hom).hom
  have ker : RingHom.ker f = p := by
    have h := congrArg (fun u : Spec (.of x.residueField) ⟶ (X) ↦ (u default).asIdeal) (Spec.map_preimage x.hom)
    change Ideal.comap f (default : Spec (.of x.residueField)).asIdeal = _ at h
    let z : Spec (.of x.residueField) := default
    rw [z.asIdeal.eq_bot_of_prime] at h
    exact h.trans centre
  let c := Ideal.ResidueField.lift p f ker.ge (by
    intro r hr
    change IsUnit (f r)
    exact isUnit_iff_ne_zero.mpr fun h ↦ hr (ker ▸ h))
  let := c.toAlgebra
  let j : SeparableClosure p.ResidueField →ₐ[p.ResidueField] x.residueField := sepClosureEmbedding _ _
  refine ⟨Spec.map (CommRingCat.ofHom j.toRingHom), ?_⟩
  rw [affineResidueGeometricPoint, ← Spec.map_comp, ← Spec.map_preimage x.hom]
  apply congrArg Spec.map
  ext r
  exact (j.commutes _).trans (Ideal.ResidueField.lift_algebraMap ..)

/-- The canonical strict germ at a prime and the Stacks strict local ring of
any geometric point above it agree over the affine coordinate ring. -/
def affineResidueStrictGermComparison (B : BigEtaleSite.{0}) (hR : B.Contains (X))
    (centre : (x.hom default).asIdeal = p) :
    letI := (affineStrictGerm B hR x).toAlgebra
    etaleCartierRingGerm (affineResidueGeometricPoint p) ≃ₐ[R] ↥(etaleLocalRing B (X) hR x) := by
  let := (affineStrictGerm B hR x).toAlgebra
  let h := affineResiduePoint_factor p x centre
  exact (smallEtaleAffineGermExtension _ _ h.choose h.choose_spec).trans (affineStrictGermComparison B hR x)

/-- For the prime of the special generic point of parameter space this is
the very ring whose geometric generic fibre gives the pro-p parameter field. -/
def parameterStrictGermComparison (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (k : ℕ) (B : BigEtaleSite.{0}) (hP : B.Contains (Spec (.of (MvPolynomial (Fin k) D))))
    (t : GeometricPoint (Spec (.of (MvPolynomial (Fin k) D))))
    (centre : (t.hom default).asIdeal = specialGenericPrime D k) :
    letI := (parameterPolynomialGerm D k).toAlgebra
    letI := (affineStrictGerm B hP t).toAlgebra
    geometricParameterRing D k ≃ₐ[MvPolynomial (Fin k) D] ↥(etaleLocalRing B _ hP t) :=
  affineResidueStrictGermComparison (specialGenericPrime D k) t B hP centre

section Parameters

open IsLocalRing
open scoped TensorProduct
variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] (k : ℕ)
local notation "P" => MvPolynomial (Fin k) D
local notation "κ" => ResidueField D

/-- Coordinates independent at the special point send it to precisely the
special generic prime. This is the independence supplied by normalization. -/
theorem independentProjection_centre {T : Type} [CommRing T] [Algebra D T]
    (x : GeometricPoint (Spec (.of T))) [Algebra (ResidueField D) x.residueField]
    (v : Fin k → T)
    (over : (Spec.preimage x.hom).hom.comp (algebraMap D T) =
      (algebraMap (κ) x.residueField).comp (residue D))
    (ind : AlgebraicIndependent (κ) ((Spec.preimage x.hom).hom ∘ v)) :
    ((x.map (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := D) v).toRingHom))).hom default).asIdeal =
      specialGenericPrime D k := by
  let ρ := (Spec.preimage x.hom).hom
  let z : Spec (.of x.residueField) := default
  change ((x.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := D) v).toRingHom)) z).asIdeal = _
  rw [← Spec.map_preimage x.hom, ← Spec.map_comp]
  ext g
  change ρ (MvPolynomial.aeval v g) ∈ z.asIdeal ↔ MvPolynomial.map (residue D) g = 0
  rw [z.asIdeal.eq_bot_of_prime, Ideal.mem_bot, MvPolynomial.map_aeval_eq_aeval_map (residue D) ρ over.symm]
  exact (map_eq_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp ind))

variable (B : BigEtaleSite.{0}) (hP : B.Contains (Spec (.of (MvPolynomial (Fin k) D))))
  (t : GeometricPoint (Spec (.of (MvPolynomial (Fin k) D))))
  (centre : (t.hom default).asIdeal = specialGenericPrime D k)
local notation "S" => geometricParameterRing D k
local notation "G" => ↥(etaleLocalRing B (Spec (.of (P))) hP t)
local notation "Ω" => AlgebraicClosure (FractionRing D)
local instance : Algebra D (G) := ((affineStrictGerm B hP t).comp MvPolynomial.C).toAlgebra
local instance : Algebra D (S) := ((parameterPolynomialGerm D k).comp MvPolynomial.C).toAlgebra
local instance : Algebra D Ω := ((algebraMap (FractionRing D) Ω).comp (algebraMap D (FractionRing D))).toAlgebra

/-- The geometric generic fibre of the parameter strict localization at the
actual image point is the algebra used in the pro-p descent calculation. -/
def strictParameterPointGenericFibreEquiv :
    Ω ⊗[D] (G) ≃ₐ[Ω] parameterConstantExtension D k := by
  let : Algebra (P) (G) := (affineStrictGerm B hP t).toAlgebra
  let : Algebra (P) (S) := (parameterPolynomialGerm D k).toAlgebra
  let e : (S) ≃ₐ[P] (G) := parameterStrictGermComparison D k B hP t centre
  let e' : (G) ≃ₐ[D] (S) := AlgEquiv.ofCommutes e.symm.toRingEquiv fun a ↦ e.symm.commutes (MvPolynomial.C a)
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) e').trans (parameterGeometricGenericFibreEquiv D k)

/-- The parameter fibre comparison takes every original polynomial to its
given value in the pro-p constant extension. -/
theorem strictParameterPointGenericFibreEquiv_polynomial (a : P) :
    strictParameterPointGenericFibreEquiv D k B hP t centre (1 ⊗ₜ[D] affineStrictGerm B hP t a) =
      (1 : Ω) ⊗ₜ[FractionRing D] parameterGenericEmbedding D k
        (algebraMap _ (FractionRing (MvPolynomial (Fin k) (FractionRing D)))
          (MvPolynomial.map (algebraMap D (FractionRing D)) a)) := by
  let : Algebra (P) (G) := (affineStrictGerm B hP t).toAlgebra
  let : Algebra (P) (S) := (parameterPolynomialGerm D k).toAlgebra
  let e : (S) ≃ₐ[P] (G) := parameterStrictGermComparison D k B hP t centre
  change parameterGeometricGenericFibreEquiv D k (1 ⊗ₜ[D] e.symm (algebraMap (P) (G) a)) = _
  rw [e.symm.commutes, parameterGeometricGenericFibreEquiv_tmul, parameterGenericEmbedding_polynomial]
  rfl

end Parameters
end DimensionGrowth.EtaleNearbyCycles
