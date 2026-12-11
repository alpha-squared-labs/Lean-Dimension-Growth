/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGeometricDVR
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Polynomial.Basic

/-! At each closed point of a smooth relative curve over a field the
small étale Cartier stalk has its discrete integer order. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
local notation "line" => Spec (.of (Polynomial k))

private theorem polynomialLine_closedDVR (y : line) (hy : IsClosed {y}) :
    IsDiscreteValuationRing ((line).presheaf.stalk y) := by
  have max := y.isClosed_singleton_iff_isMaximal.mp hy
  have nb : y.asIdeal ≠ ⊥ := by
    intro eq
    rw [eq] at max
    exact Polynomial.not_isField k (Ring.isField_iff_maximal_bot.mpr max)
  let S := (line).presheaf.stalk y
  let : Algebra (Polynomial k) S := (StructureSheaf.toStalk (Polynomial k) y).hom.toAlgebra
  have : IsLocalization.AtPrime S y.asIdeal := StructureSheaf.IsLocalization.to_stalk (Polynomial k) y
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial k) nb S

omit [IsIntegral X] in
/-- At a closed point of a smooth relative curve the ordinary local ring
is a domain and a DVR, including when the curve is disconnected. -/
theorem smoothCurve_closedPoint_domain_dvr (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]
    (x : X) (closed : IsClosed {x}) : ∃ dom : IsDomain (X.presheaf.stalk x),
      @IsDiscreteValuationRing (X.presheaf.stalk x) _ dom := by
  obtain ⟨V,_,hx,g,hg,_⟩ := SmoothOfRelativeDimension.exists_etale_affineSpace f 1 x
  let t : V.toScheme := ⟨x,hx⟩
  let e := (MvPolynomial.uniqueAlgEquiv k (ULift (Fin 1))).toRingEquiv.toCommRingCatIso
  let h : V.toScheme ⟶ line := g ≫ (AffineSpace.SpecIso _ (.of k)).hom ≫ (Scheme.Spec.mapIso e.symm.op).hom
  have : Etale h := by dsimp only [h]; infer_instance
  have ht : IsClosed {t} := by
    have pre : V.ι ⁻¹' ({x} : Set X) = {t}  := by
      ext v
      change v.val = t.val ↔ v = t
      exact ⟨Subtype.ext,congrArg Subtype.val⟩
    exact pre ▸ closed.preimage V.ι.continuous
  have hc : IsClosed {h t} := h.closedPoints_subset_preimage_closedPoints ht
  have dvr := polynomialLine_closedDVR (h t) hc
  let R := (line).presheaf.stalk (h t)
  let S := V.toScheme.presheaf.stalk t
  let := (h.stalkMap t).hom.toAlgebra
  have : Module.Flat R S := Flat.stalkMap h t
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap h t
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap h t
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (h.stalkMap t).hom)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨dom,dv,_⟩ := cartier_unramifiedLocalDVR (S := S) hπ
  let equiv := (asIso (V.ι.stalkMap t)).symm.commRingCatIsoToRingEquiv
  change ∃ dom : IsDomain (X.presheaf.stalk (V.ι t)), @IsDiscreteValuationRing _ _ dom
  let domX := equiv.symm.injective.isDomain equiv.symm.toRingHom
  exact ⟨domX, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing equiv⟩

/-- At every closed point of a smooth integral relative curve over a field
the ordinary Zariski local ring is a DVR. -/
theorem smoothCartier_closedPointDVR (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]
    (x : X) (closed : IsClosed {x}) : IsDiscreteValuationRing (X.presheaf.stalk x) :=
  (smoothCurve_closedPoint_domain_dvr f x closed).choose_spec

/-- The integer order on the actual Cartier stalk at a geometric
point over any closed point of a smooth relative curve. -/
def etaleCartierSmoothCurveStalkOrder (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (closed : IsClosed {s default}) :
    ((Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{0})).obj (etaleCartierSequence X).X₃ ≃+ ℤ := by
  have dvr := smoothCartier_closedPointDVR f (s default) closed
  apply etaleCartierZariskiDVRStalkOrder s
  intro eq
  apply IsDiscreteValuationRing.not_isField (X.presheaf.stalk (s default))
  rw [eq]
  exact Field.toIsField X.functionField

end DimensionGrowth.EtaleCompactSections
