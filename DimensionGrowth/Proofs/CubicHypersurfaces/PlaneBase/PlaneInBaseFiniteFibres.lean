/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedHyperplane
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! The open fibres of the complete set of multiples of one linear form
and the resulting original-field essential quotient in the count with a plane in the base. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {t n : ℕ}

/-- On the marked open, equal quadratic output values identify points up to sign. -/
theorem planeBase_openFibre_pair (y : Module.Dual k (Vec k t)) (e : Vec k t ≃ₗ[k] Vec k t)
    {a b : Vec k t} (live : y a≠0) (eq : y a • e a = y b • e b) : a=b ∨ a= -b := by
  have raw : y a • a = y b • b := e.injective (by rwa [map_smul,map_smul])
  have squares := congrArg y raw
  simp only [map_smul,smul_eq_mul,←sq] at squares
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with same | opp
  · exact Or.inl (smul_right_injective _ live (by rwa [←same] at raw))
  · apply Or.inr
    apply smul_right_injective _ live
    change y a • a=y a • (-b)
    rw [raw,opp,neg_smul,smul_neg,neg_neg]

theorem planeBase_openFibre_finite (y : Module.Dual k (Vec k t)) (e : Vec k t ≃ₗ[k] Vec k t) (v : Vec k t) :
    {a : Vec k t | y a≠0 ∧ y a • e a=v}.Finite := by
  let S := {a : Vec k t | y a≠0 ∧ y a • e a=v}
  rcases S.eq_empty_or_nonempty with empty | ⟨b,hb⟩
  · change S.Finite
    rw [empty];exact Set.finite_empty
  apply (Set.toFinite ({b,-b} : Set (Vec k t))).subset
  intro a ha
  simpa using planeBase_openFibre_pair y e ha.1 (ha.2.trans hb.2.symm)

/-- The functional on the output obtained by applying y after the inverse frame
cuts out a nonempty principal open of finite fibres. -/
theorem planeBase_genericallyFinite (M : NormalForms k t t) (y : Module.Dual k (Vec k t))
    (e : Vec k t ≃ₗ[k] Vec k t) (ny : y≠0) (values : ∀ a,M.mapValue a=y a • e a) : M.genericallyFinite := by
  let g := y.comp e.symm.toLinearMap
  have live : ∃ z,y z≠0 := by
    by_contra! all
    exact ny (LinearMap.ext all)
  obtain ⟨x,hx⟩ := live
  have test (a : Vec k t) : eval (M.mapValue a) (functionalPolynomial g)=y a*y a := by
    rw [eval_functionalPolynomial,values]
    simp [g]
  refine ⟨functionalPolynomial g,⟨x,by rw [test];exact mul_ne_zero hx hx⟩,fun v good ↦ ?_⟩
  apply (planeBase_openFibre_finite y e v).subset
  intro a ha
  change M.mapValue a=v at ha
  refine ⟨fun zero ↦ good ?_,(values a).symm.trans ha⟩
  rw [←ha,test,zero,zero_mul]

/-- The eight effective variables can be taken in a quotient over the original
residue field. Its output system and free directions are geometrically defined. -/
theorem planeBase_residueQuotient [Fintype k] (F : Poly k n) (char : 3<ringChar k) (geo : geoForm 3 F)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    effective F=8 ∧ ∃ (G : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ geomNormal G 4 4 (fun M ↦ containsPlane M.base) := by
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  apply normalForms_residueQuotient (fun M : NormalForms (Alg k) 4 4 ↦ containsPlane M.base) _ char geo shape
  intro M G plane model hom
  obtain ⟨y,e,ny,values⟩ := (quaternaryPlaneBase_fullSystem M).mp plane
  exact M.genericallyFinite_effective model (planeBase_genericallyFinite M y e ny values) hom

end DimensionGrowth
